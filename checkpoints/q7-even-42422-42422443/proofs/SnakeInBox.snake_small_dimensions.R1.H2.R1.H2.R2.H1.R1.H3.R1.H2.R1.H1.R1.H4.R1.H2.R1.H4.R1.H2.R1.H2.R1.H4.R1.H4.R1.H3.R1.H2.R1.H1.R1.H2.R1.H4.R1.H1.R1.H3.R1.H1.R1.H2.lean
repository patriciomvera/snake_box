import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 801715507442368520) (lf 57349)) (node (lf 8117288054694580748428) (lf 9150449830861283524624) (lf 909824989048946738) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 9150566947541339553850) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 122606553202724) (lf 7315726437) (lf 7315726437))) (node (node (lf 1188963496839159812) (lf 3244363) (lf 801717706465624076) (lf 1188963496839159812)) (node (lf 30239724199943) (lf 8855301930079440338968) (lf 8707773037675025088580) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 9298140911126400680014) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554573168868) (lf 1004411580500721714) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907356971112272592904) (lf 3342701) (lf 8117369114535909539860) (lf 82209907356971112272592904)) (node (lf 8929061901273685835922) (lf 8265096193911231774748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 1004410478170505224) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 122608700489796) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 1116998271643877440) (lf 8707709969688055742500) (lf 14429642887)) (node (lf 138001260109995) (lf 119860995244116) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556749) (lf 860278798225293332) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 122609640210514) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335431) (lf 3309867) (lf 8707709954294892953608) (lf 1335431)) (node (lf 1269903) (lf 8855391997673941401616) (lf 846777890384609336) (lf 1269903)) (node (lf 58829979623499) (lf 9150548936441364922432) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986815079) (lf 1004411579695415334) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3342673) (lf 846753702739410956) (lf 2885804043)) (node (lf 12349390984) (lf 9298086838244058185752) (lf 1062958370958999622) (lf 12349390984)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 860290895269298232) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 3416479) (lf 7453331363877431509012) (lf 10134659219)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 105012488208392) (lf 5839167513) (lf 5839167513)) (node (lf 140754200477880) (lf 108864469598278) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6789122479188201341064) (lf 1080981569252753494) (lf 7305757421183091310630) (lf 6789122479188201341064)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 909808494965243924) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 129749620686943) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 945830695518486536) (lf 4630683653)) (node (lf 6509830169) (lf 702645109854011416) (lf 945857082321141816) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1008922871206674508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1621361844068098148) (lf 122606687518758) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 990868890010124300) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 105563585773596) (lf 129749620686928) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 9298167939321234718810) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1062954527768805432) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 981874338628845584) (lf 891794097865015316) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 12482871354) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978075) (lf 1004400582834143244) (lf 67626206978075) (lf 67626206978075)) (node (lf 70926889558077) (lf 108859436556358) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 7895891089861657165840) (lf 7453367404769078444074) (lf 12550627467)) (node (lf 4362575929) (lf 1008901980485681198) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 81371645861908) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 7748263089678137262088) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 666609716033650700) (lf 2617368583)) (node (lf 319523) (lf 138548666662936) (lf 909830485801779260) (lf 319523)) (node (lf 59928820162573) (lf 1135039055815114828) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712141) (lf 990896932791222314) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3195235) (lf 8707610881700160389140) (lf 5301985295)) (node (lf 7583834129) (lf 9150422815860589019164) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158293) (lf 860268901815189512) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 105015977771068) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14295474325) (lf 13825761358) (lf 81371645935636) (lf 14295474325)) (node (lf 16711688377) (lf 138551351017536) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 945832893937762316) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513899808129212) (lf 122609103437898) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186389) (lf 119856431841296) (lf 7231970451485188653106) (lf 103914386186389)) (node (lf 11953940565911115702338) (lf 9150422830154240180278) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 106994141370981130044981282) (lf 891802892548751396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 6789140484234552836104) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 7231952413996934955016) (lf 548869)) (node (lf 8117414157133615890572) (lf 1080943082922934288) (lf 97864320155698) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1116998268757835840) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 105014367256612) (lf 7852630117) (lf 7852630117))) (node (node (lf 1122439) (lf 3391821) (lf 7453313345080875483148) (lf 1122439)) (node (lf 12282355879) (lf 954846689524023320) (lf 1062957271447371844) (lf 12282355879)) (node (lf 44535523155985) (lf 9298239990318203011150) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 945860937054306354) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3482023) (lf 6936804515414115024916) (lf 720655664502898824)) (node (lf 12685041829) (lf 8265105201110486532124) (lf 12685041829) (lf 12685041829)) (node (lf 120960574849172) (lf 74773166686216) (lf 120960574849172) (lf 120960574849172)) (node (lf 66528440393833) (lf 1004423676336767044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301641) (lf 119857706909772) (lf 909817291662245924) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 138552693194836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726983244) (lf 1004396185324437524) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445859000902036996286) (lf 115461539659858) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3244337) (lf 7748515291257270468616) (lf 1597579)) (node (lf 1564823) (lf 9150548910053085855760) (lf 846777892800528440) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 9298167925027583557696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 122606687223846) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3277139) (lf 882782498147827724) (lf 10403029131)) (node (lf 10994520702000933650442) (lf 9150539907251877609496) (lf 990902974870585418) (lf 10994520702000933650442)) (node (lf 50033618214931) (lf 8265123247394833252438) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722695761) (lf 1004411580903374904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 3383707) (lf 846758100785922068) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 666609717040283660) (lf 8120967253) (lf 8120967253)) (node (lf 8255135803) (lf 945864779774967878) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278472) (lf 1117012567442522202) (lf 846767997195878438) (lf 828750302635278472)) (node (lf 16980091037) (lf 7084369475098456277038) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520860) (lf 945860935041040404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018097) (lf 14966227048) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8707854069482969071624) (lf 11074084997)) (node (lf 10805813401) (lf 95667712540696) (lf 101162855039032) (lf 10805813401)) (node (lf 44535388921869) (lf 1008923970718318668) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255266859) (lf 1004406082405629994) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887797112474236461060) (lf 3277149) (lf 945832894541742092) (lf 9887797112474236461060)) (node (lf 7449468971) (lf 117658213859356) (lf 1062964968565866578) (lf 7449468971)) (node (lf 8929188018558074372242) (lf 9298240000213807661152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 122607895478328) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876947) (lf 1134996725959720976) (lf 8707773011286746021908) (lf 10268876947)) (node (lf 1515703) (lf 123157785346106) (lf 1515703) (lf 1515703)) (node (lf 121510733439179) (lf 1004406080392364044) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 945866978798223434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 85771570872336) (lf 909820588586516522) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 9298086850338686091310) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140752589668572) (lf 860280998322323492) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 630578722407284744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 6936714439023520940044) (lf 9597689991)) (node (lf 1368227) (lf 7895990173451506008088) (lf 1062952873400860732) (lf 1368227)) (node (lf 59929625468941) (lf 8265096221399022469198) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408036) (lf 1062954526829281322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3342691) (lf 6936741465019331723284) (lf 13892722831)) (node (lf 167133284139024) (lf 9298023790048298139676) (lf 167133284139024) (lf 167133284139024)) (node (lf 7852433477) (lf 738665112055087112) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 1062972120223285308) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 15033983072) (lf 8117369123332002562084) (lf 1677910035)) (node (lf 33539064487979) (lf 14630469708) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294605) (lf 105012756545548) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 122610311200848) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 138548129792016) (lf 846774593460338738) (lf 121508719730843)) (node (lf 97926681115943859833552900) (lf 9298023804341949300790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1004413778584485924) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 7231889363602151653384) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 8707691939896383438856) (lf 286739)) (node (lf 778267) (lf 8043708236831480463376) (lf 990889781536456754) (lf 778267)) (node (lf 13289160840) (lf 9150512907644345892928) (lf 13289160840) (lf 13289160840)) (node (lf 7852564517) (lf 1004396186532397094) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122437) (lf 3440975) (lf 8707691942095406694412) (lf 1122437)) (node (lf 15503646887) (lf 1080947480969445400) (lf 945863681672626244) (lf 15503646887)) (node (lf 62128917192781) (lf 8855401042256591503444) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 105015306682418) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662154376) (lf 3277173) (lf 828743700665794580) (lf 87970662154376)) (node (lf 12685090965) (lf 9150593952646429409308) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 990866691188293640) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 1062957277017636932) (lf 8121131113) (lf 8121131113))) (node (node (lf 31338296188937) (lf 981897979403911246) (lf 90166933454884) (lf 31338296188937)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 860290892853379092) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 122610311299164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3227955) (lf 909801896888844296) (lf 872488965)) (node (lf 8191210140627507527822) (lf 8855446040869469945872) (lf 8117450199120411656248) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3211609) (lf 882782500563746828) (lf 13624270987)) (node (lf 102816082649227) (lf 9150548914451132366872) (lf 990902975675990090) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 8855446079352376918102) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584161873) (lf 122607895183416) (lf 7584161873) (lf 7584161873))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 882786896194338836) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956272724) (lf 1004392886252634124) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980598971) (lf 1004423676470984774) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1135043453861691459) (lf 909818389563260966) (lf 6107144219)) (node (lf 516155) (lf 9150404811357684154414) (lf 516155) (lf 516155)) (node (lf 794719) (lf 1004423673115541524) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 5460866824533992112136) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 1062924286635638792) (lf 13221601413)) (node (lf 10805780625) (lf 10201169944) (lf 101162855235640) (lf 10805780625)) (node (lf 59929625469003) (lf 1008926169741606988) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3375457) (lf 76973599424524) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 136349911810076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820755) (lf 105012756471820) (lf 6241820755) (lf 6241820755)) (node (lf 16846315699) (lf 891817742196850748) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 1116999920173121560) (lf 81370840432660) (lf 14295408787)) (node (lf 16711622839) (lf 12885524544) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 891817738975625228) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180221) (lf 111063493050442) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569877) (lf 95667175669776) (lf 1062942977796210730) (lf 51131384569877)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 140752589668512) (lf 860288694903832612) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 6936642379230459625480) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 6936723446222775697420) (lf 11208351879)) (node (lf 160531180961796) (lf 9150368770466037219352) (lf 8707854098070271393852) (lf 160531180961796)) (node (lf 44535523139655) (lf 8043744299713359953998) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314358860) (lf 860288695843356722) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892706439) (lf 3260777) (lf 765693307493105684) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 1008892084881031196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 860280996443275272) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 891820491177246788) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 16643981347) (lf 828752498369429540) (lf 5838921751)) (node (lf 32439015923739) (lf 16912449612) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398229021) (lf 1062926485121916940) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 129749620613200) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 8264925050528321617936) (lf 8117450195821876772914) (lf 103914654638221)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 945860936114782244) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 765686710423339016) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 846751502105542664) (lf 1204357)) (node (lf 1319055) (lf 9298086833846011674640) (lf 97864320352306) (lf 1319055)) (node (lf 1605768) (lf 9298113881832055013440) (lf 1605768) (lf 1605768)) (node (lf 15369543845) (lf 1004403883113906214) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253513) (lf 3211601) (lf 7453331359479384997900) (lf 1253513)) (node (lf 12416508041) (lf 8043708241229526974488) (lf 1062957271984472132) (lf 12416508041)) (node (lf 12396716473473078771788) (lf 8855419056655101018196) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040911055) (lf 97864320016434) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 3449251) (lf 8707691946493453205524) (lf 3422740499)) (node (lf 103366442500244) (lf 100067235512366) (lf 103366442500244) (lf 103366442500244)) (node (lf 1108007568553853078) (lf 122604674154504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17181909238) (lf 107759924928580) (lf 17181909238) (lf 17181909238))) (node (node (lf 101715094462613) (lf 1135020366734786638) (lf 90167738957860) (lf 101715094462613)) (node (lf 1423205656064114716) (lf 136354072559706) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053766813) (lf 1004410478975811604) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 120959097798748) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 990866690986868744) (lf 1409392645)) (node (lf 4362346525) (lf 85772107743256) (lf 909828285167910968) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1117005965339246668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044900) (lf 1062954526560845862) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 8117477196528920117260) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 9150593950447406153752) (lf 1062964968028782672) (lf 837765199679471754)) (node (lf 118211795902611) (lf 9298239994716249522262) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175186156) (lf 1004423675531460664) (lf 16175186156) (lf 16175186156))) (node (node (lf 46731190542357) (lf 89619861962768) (lf 8707745989688981749780) (lf 46731190542357)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 1549304248956272664) (lf 765688908842614796) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846250171) (lf 1062958376529264710) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 6715299469142098378768) (lf 1062940779310055462) (lf 12550643867)) (node (lf 1564859) (lf 7822284274044454305838) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 1062954525352886292) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 6936606350433440595976) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3309885) (lf 6789068428839538032652) (lf 1105927)) (node (lf 15100813457) (lf 119856968712216) (lf 882808888037507132) (lf 15100813457)) (node (lf 59928820162629) (lf 1080987063388209228) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 93464864358442) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798148) (lf 3490145) (lf 738671708118220820) (lf 85771571798148)) (node (lf 8781505959233624260750) (lf 7084369465202851627036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 122610311200831) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 945860937725395004) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 12886237248) (lf 945837293393559572) (lf 10268876933)) (node (lf 1515673) (lf 119859653066816) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029675162) (lf 1004413776973873164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 1062960569982378058) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280076) (lf 9664299024) (lf 1062942977796407338) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 9150566940944269787182) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 882810541331480612) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 8117233999950018412552) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 765688909446594572) (lf 9739988966106397196292)) (node (lf 1315106069256880132) (lf 9297996766251510611992) (lf 1062952873937961020) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 882803389875388466) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140957193) (lf 3195245) (lf 7231925398996240449556) (lf 1140957193)) (node (lf 16308953267) (lf 7896134290838605381660) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785941) (lf 1004403881100640264) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 909834883244310596) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 105564055633984) (lf 846766895268331556) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 131955220676686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 122604942688268) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 990907373118521426) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 9150404794865009737744) (lf 891810588123512882) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 9150449853951027707962) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990851) (lf 990882084351082532) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 6936777487219280986120) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 8707664918298619166728) (lf 90117)) (node (lf 8117414157133615939732) (lf 927820693310636048) (lf 945853783786258482) (lf 8117414157133615939732)) (node (lf 13893165191) (lf 9298140900131284402234) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 1062954526426628132) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907719) (lf 3260747) (lf 801717707270930444) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 9150449835259330035736) (lf 945863679390908484) (lf 10847144912193109418018)) (node (lf 1071978770998018190) (lf 8855446074954330406990) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 909824987639660594) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3285391) (lf 801722104512135188) (lf 79724190736521)) (node (lf 12685090995) (lf 8855392004271011168284) (lf 12685090995) (lf 12685090995)) (node (lf 120960574963860) (lf 891817738707189768) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781943) (lf 945863680263340100) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 116559171977292) (lf 846766897684250660) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51132995575837) (lf 1004393986301149204) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 1062964973599031378) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597575) (lf 3326251) (lf 846751504521461768) (lf 1597575)) (node (lf 1564827) (lf 8043744265628499492880) (lf 7748479288848530505784) (lf 1564827)) (node (lf 58829979639883) (lf 8265123235300205346880) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 909832139229970470) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885902347) (lf 3162451) (lf 8707709956493916209164) (lf 2885902347)) (node (lf 12349374600) (lf 7896161310237346398232) (lf 108859436433478) (lf 12349374600)) (node (lf 50033618231379) (lf 9298167936022699835476) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 882810542673657912) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3506557) (lf 846758099175309332) (lf 10403094675)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 74774576095240) (lf 8120967255) (lf 8120967255)) (node (lf 17181909176) (lf 108858027147334) (lf 17181909176) (lf 17181909176))) (node (node (lf 720660063086346376) (lf 1117010363385823267) (lf 7748479278952925855782) (lf 720660063086346376)) (node (lf 12953559197) (lf 136355548954736) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520916) (lf 1004413777510744084) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050865) (lf 129757338239080) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 8707809033486695284744) (lf 4630814725)) (node (lf 4362346513) (lf 8264843990133075312664) (lf 990893079265935416) (lf 4362346513)) (node (lf 44535388921925) (lf 1117009263874179148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 860285396771553322) (lf 1925227) (lf 1925227))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 76972793921548) (lf 9887797105876965343236)) (node (lf 1433647) (lf 10469605404) (lf 7785480272) (lf 1433647)) (node (lf 133605092909203) (lf 9298239996915272777818) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1062972119954849848) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046450943836164) (lf 1008895936393117712) (lf 909808493958610964) (lf 10182981046450943836164)) (node (lf 1405189058262908952) (lf 113262180548666) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 104575551798932480008470554) (lf 860288693293219852) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 122608835002438) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 8264825971336519286800) (lf 882798990822244394) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 7822347324439237607470) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321745) (lf 122605479559188) (lf 6510321745) (lf 6510321745)) (node (lf 3318163) (lf 8117197971152999383048) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 666609717644263436) (lf 4764852231)) (node (lf 352291) (lf 6715398552731947221016) (lf 945859281344397372) (lf 352291)) (node (lf 59929625468997) (lf 1135043453861691468) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 1004423674591936554) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 3228003) (lf 747678909788897300) (lf 9731956875)) (node (lf 167130062766096) (lf 9297996768450533867548) (lf 167130062766096) (lf 167130062766096)) (node (lf 6241820741) (lf 666607518017028104) (lf 6241820741) (lf 6241820741)) (node (lf 13724918087124272316500) (lf 103361073111100) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408773) (lf 14362894422) (lf 1062930883705405460) (lf 14295408773)) (node (lf 136902151184537) (lf 13825065036) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555817037) (lf 1004418175020449804) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548160517701820) (lf 115455096930384) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121506572230805) (lf 123154966773776) (lf 846774591849726002) (lf 121506572230805)) (node (lf 11953868503918561476612) (lf 864791189114060854) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892581) (lf 1004411579561197604) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 6936723444023752441864) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 7453313342881852227592) (lf 90119)) (node (lf 270363) (lf 1116971880478769168) (lf 945853785262669874) (lf 270363)) (node (lf 8486466157489704943750) (lf 7822347334334842257472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 90167738884132) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907717) (lf 3539277) (lf 828739302619283468) (lf 9731907717)) (node (lf 11745419399) (lf 963853888912982040) (lf 107759924805700) (lf 11745419399)) (node (lf 62128917192783) (lf 9298276019115222040654) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 1004418177570586674) (lf 7449731119) (lf 7449731119))) (node (node (lf 79724123619464) (lf 3178869) (lf 7231952420594004721684) (lf 79724123619464)) (node (lf 12685041813) (lf 8265123215508996046876) (lf 12685041813) (lf 12685041813)) (node (lf 1761367) (lf 122604673957896) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 107764958167108) (lf 8121147509) (lf 8121147509))) (node (node (lf 31337759285257) (lf 123156241842252) (lf 909817292467552292) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105180088500219139439820828) (lf 1004400583371014164) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105473) (lf 115456506323026) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3326257) (lf 8117450172732132589576) (lf 1335443)) (node (lf 1826967) (lf 9298122862643030704144) (lf 7453367412465659838520) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 9150666030031676768320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 945860936248999974) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3293523) (lf 8117450174931155845132) (lf 11476770955)) (node (lf 10994736881380318601250) (lf 8043744270026546003992) (lf 111057654382666) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 8855419057754612645974) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194665) (lf 1004413779926663224) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013756563) (lf 3408255) (lf 8707709960891962720276) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 131953073193006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 1004384090159480844) (lf 6510256153) (lf 6510256153)) (node (lf 16980599027) (lf 1004418178912763974) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635262088) (lf 1080987066810892384) (lf 882796791798988838) (lf 828750302635262088)) (node (lf 1135012671898730652) (lf 819750794793762862) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135028616763703452) (lf 945837291984273428) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018081) (lf 129755190820972) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 990866692597579784) (lf 13221568645)) (node (lf 10805813393) (lf 100065759117336) (lf 945857084602859576) (lf 10805813393)) (node (lf 51132458688581) (lf 1080981565829988428) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 882810541734133802) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3293533) (lf 990868890815528972) (lf 86321394720907)) (node (lf 7449468967) (lf 119857237147676) (lf 1062970465587101788) (lf 7449468967)) (node (lf 8929206032956583854226) (lf 9298276029010826690656) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 882810542942093372) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235091) (lf 10939990040) (lf 909808496374530068) (lf 117108257235091)) (node (lf 12416639129) (lf 131953878499386) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 882810539720867852) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 1004418179181199434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477269) (lf 7084252365015470014480) (lf 8707773023381373927466) (lf 33537319477269)) (node (lf 1153027620231151776) (lf 8855392014166615818286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709958095008) (lf 1004396186398179364) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 6051198663690790535176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 738667310071709708) (lf 10134560903)) (node (lf 1400995) (lf 8043564126041450856472) (lf 103361878294588) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 8855392031758801862734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144652) (lf 1062972119015325738) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222795) (lf 3178857) (lf 7231889370199221420052) (lf 11745222795)) (node (lf 1466419) (lf 954848888547278876) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 1004392885984198664) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 105015977869372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 16107462768) (lf 801730901410463780) (lf 1677910023)) (node (lf 67624059232307) (lf 15033172044) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718605909) (lf 76972794044428) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 12818645072) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 6715398548333900709904) (lf 8707709977384637136946) (lf 88521223348365)) (node (lf 15369674949) (lf 1116992771199696950) (lf 15369674949) (lf 15369674949)) (node (lf 1876131) (lf 105014366961700) (lf 1876131) (lf 1876131)) (node (lf 3227925) (lf 7453250292487068925960) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 828737106011947016) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 8265069165716397735952) (lf 8707854092572713254962) (lf 86441664369572614215221262)) (node (lf 13289160840) (lf 9298086860234290741312) (lf 13289160840) (lf 13289160840)) (node (lf 6778560549) (lf 860285396503117862) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268844169) (lf 3457359) (lf 828739305035202572) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 1116976278525280280) (lf 990899677946413124) (lf 8486322024707295297670)) (node (lf 53331750395921) (lf 9150548947436481200212) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 122607492726834) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3309941) (lf 7748461254658811691028) (lf 1204243)) (node (lf 12416491669) (lf 9298167905236374257692) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951430) (lf 1004423672310235144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 1062957271447494724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825410057) (lf 1008919577168183374) (lf 1062939679261327396) (lf 3825410057)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 1004406080929234964) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 1062970471157170268) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 909801898499457032) (lf 1409359877)) (node (lf 1318945) (lf 9150593946049359642640) (lf 8707746009480191049784) (lf 1318945)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 1108016365720617126) (lf 105014501376038) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476885643) (lf 3227993) (lf 891789697402585100) (lf 11476885643)) (node (lf 129205167055019) (lf 8265123213309972791320) (lf 111058459885642) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 9150593984532266614870) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184976) (lf 945860937456959544) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1220629) (lf 734172510832263184) (lf 7748515297854340235284) (lf 1220629)) (node (lf 9076653869361651925142) (lf 12214435894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054145634328) (lf 860278797688422412) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846315739) (lf 108864469794886) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 5756068777307456864272) (lf 91266445082662) (lf 6107389979)) (node (lf 516151) (lf 9297978763947629002798) (lf 516151) (lf 516151)) (node (lf 778331) (lf 105013293416468) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 6051162634893771505672) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3178813) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 12953329817) (lf 113259898847256) (lf 1062950674914705464) (lf 12953329817)) (node (lf 51132458688525) (lf 1080983764853276748) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 3408225) (lf 1062926485658894348) (lf 79174300680324)) (node (lf 1071961176664260774) (lf 138548935098396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933445) (lf 122606552866852) (lf 5704933445) (lf 5704933445)) (node (lf 16309182643) (lf 1004411581171810364) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 11677319203) (lf 1062930883168305172) (lf 86321931657349)) (node (lf 1581241) (lf 113262583201856) (lf 1581241) (lf 1581241)) (node (lf 120410684874907) (lf 891789698409218060) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067049149) (lf 111057654505546) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 100065222246416) (lf 93466273644586) (lf 51131384569869)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1004403882979688484) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 747674509326467084) (lf 11208417415)) (node (lf 160535408844834) (lf 819738700165857304) (lf 990895279899902012) (lf 160535408844834)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 1004403883919212594) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 3309929) (lf 8707628896098669903892) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1116978477548535836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 1004396184519131144) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 16644333688) (lf 8707691955289546227748) (lf 10268893331)) (node (lf 67623924949035) (lf 116562057658446) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1062972117002059788) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 129757338239056) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682637) (lf 9150368766067990708240) (lf 882803390479368242) (lf 121506840682637)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 945846088077295652) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 8707628889501600137224) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 7748479262460251439112) (lf 1335429)) (node (lf 1564833) (lf 7896161305839299887120) (lf 1062947376379822130) (lf 1564833)) (node (lf 1663051) (lf 8043744292016778559552) (lf 1663051) (lf 1663051)) (node (lf 129757741613220) (lf 860290894061338662) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1138699) (lf 3244369) (lf 846753701128798220) (lf 1138699)) (node (lf 12416491657) (lf 8265069170114444247064) (lf 909835983359918150) (lf 12416491657)) (node (lf 12396644407632502292496) (lf 9150566961834990714964) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911023) (lf 105015306780722) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 3187075) (lf 828743703081713684) (lf 5570224147)) (node (lf 101167016476820) (lf 102266258800686) (lf 101167016476820) (lf 101167016476820)) (node (lf 9076798001593970114710) (lf 1062954524547579912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477880) (lf 122608700784708) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520954912905) (lf 1008922875703066708) (lf 1062939679798427684) (lf 88520954912905)) (node (lf 12953559227) (lf 138553095848026) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218709) (lf 891817739512496148) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969249) (lf 120954064461916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 74773770665992) (lf 2483134469)) (node (lf 6509830173) (lf 6715317487938654404632) (lf 909828286778523704) (lf 6509830173)) (node (lf 981897982089117834) (lf 1135020364117164108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1621357445551800420) (lf 1062972118746890278) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 3359067) (lf 909804097522712588) (lf 1155085)) (node (lf 1053944579064422562) (lf 9150666008041444212760) (lf 120953259130960) (lf 1053944579064422562)) (node (lf 133605361361107) (lf 9298276023513268551766) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541484) (lf 105015709335608) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182728842672787832836) (lf 927831143100301328) (lf 882786898610257940) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549304248956256280) (lf 1004396184787566604) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16846119099) (lf 1062958370959122502) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 7084234350616960499728) (lf 801734199945347114) (lf 14698127515)) (node (lf 1564855) (lf 7896071250339426730030) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 1062930883168428052) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 7231754255613330292744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 6936642381429482881036) (lf 1006706695)) (node (lf 15101075617) (lf 123155503644696) (lf 882808888842813500) (lf 15101075617)) (node (lf 44535388872717) (lf 1117015860944044108) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 122606955659306) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3514795) (lf 738671710534139924) (lf 1140973575)) (node (lf 4362461201) (lf 9150404801462079504412) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045651) (lf 129755190755423) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1004418178241675324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108257235077) (lf 12885450816) (lf 8707854076080038838292) (lf 117108257235077)) (node (lf 2039993) (lf 123158187999296) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029609626) (lf 76972189941772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 1062972121162809418) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663780156267462668) (lf 113259361976336) (lf 93466273841194) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 882795693293994020) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 666607518621007880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 8707628891700623392780) (lf 1188959098322862084)) (node (lf 1351813) (lf 864774696439644184) (lf 909834882237677636) (lf 1351813)) (node (lf 131405532717199) (lf 8265123242996786741326) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 1004410480989077554) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44531361882121) (lf 3244397) (lf 7453286327881157722132) (lf 44531361882121)) (node (lf 12550824083) (lf 8043708243428550230044) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 860290892048072712) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 1004413780731969604) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 107215269232704) (lf 7748479277853414228004) (lf 12282159251)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057741) (lf 860277698713649172) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 1004423677276291154) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 7822284257551779889168) (lf 891810590539431986) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 8265069188806141919290) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990819) (lf 1004423674189283364) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 801715505831755784) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 801715508247674888) (lf 155653)) (node (lf 8117414157133615939724) (lf 963849490866470928) (lf 990889780731052082) (lf 8117414157133615939724)) (node (lf 15503909063) (lf 9298167921729048674362) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 1062939679261450276) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778631) (lf 3342667) (lf 6936804511016068513804) (lf 10268778631)) (node (lf 10847144907794593103878) (lf 9298023787849274884120) (lf 990899676335702084) (lf 10847144907794593103878)) (node (lf 53331750412365) (lf 9150593980134220103758) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211051) (lf 97862910869554) (lf 7584211051) (lf 7584211051))) (node (node (lf 88520417976457) (lf 3375473) (lf 8707664924895688933396) (lf 88520417976457)) (node (lf 12416606373) (lf 9298113862040845713436) (lf 12416606373) (lf 12416606373)) (node (lf 117112082825364) (lf 1004411577682149384) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577650871) (lf 1004418178778546244) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 116561319460940) (lf 882795692287361060) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 131955623329876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 860280997248581652) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 1062964968028889170) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1204363) (lf 3359023) (lf 7453367386077380771848) (lf 1204363)) (node (lf 1826971) (lf 8265105194513416765456) (lf 8117414170323392626744) (lf 1826971)) (node (lf 50033081278475) (lf 8855446067257749012544) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 1004413778718703654) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033517067) (lf 3195219) (lf 846753703544717324) (lf 5033517067)) (node (lf 1400875) (lf 8265096191712208519192) (lf 1062958370959196230) (lf 1400875)) (node (lf 63228026200147) (lf 9150666041026793046100) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211053) (lf 882806688410271800) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 3539325) (lf 7748479269057321205780) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 117659421818926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 122604674252808) (lf 6510272537) (lf 6510272537)) (node (lf 8389615707) (lf 122608834707526) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278484) (lf 1117010366271782998) (lf 8117414160427787976742) (lf 828750302635278484)) (node (lf 16980123837) (lf 138554572243056) (lf 16980123837) (lf 16980123837)) (node (lf 1008927827197329564) (lf 81370236452884) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 12818743400) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 945830696323792904) (lf 9463472261)) (node (lf 6509830161) (lf 9150287705672744402968) (lf 101162049732664) (lf 6509830161)) (node (lf 51132727140427) (lf 1135023662652096588) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742795) (lf 860288695306485802) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474236461066) (lf 3178845) (lf 1062926485121794060) (lf 9887797112474236461066)) (node (lf 3154468903) (lf 113260167282716) (lf 129750157590608) (lf 3154468903)) (node (lf 8929206034056162730178) (lf 9298276025712291807322) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679219) (lf 105015709433912) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187332) (lf 1080943082922598416) (lf 8117477200926966628372) (lf 10182981046451145187332)) (node (lf 1405189058732695576) (lf 116560715481146) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 104576584825608357357961242) (lf 860290892316508172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 111057050402890) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 8855121781696298680336) (lf 882798992432857130) (lf 14698373275)) (node (lf 869299194305118368) (lf 8043708253324154880046) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106390194929471084095471648) (lf 860278799299035172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 630578721601978376) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 8707529812508821061644) (lf 4764917767)) (node (lf 417827) (lf 7084333434206809341976) (lf 990895278289190972) (lf 417827)) (node (lf 51132458639373) (lf 7896161339924160348238) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 105014769811498) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 3260771) (lf 6567806583544469602324) (lf 9731956871)) (node (lf 167133284139054) (lf 8265006121918684200988) (lf 167133284139054) (lf 167133284139054)) (node (lf 7852499029) (lf 1004384089891045384) (lf 7852499029) (lf 7852499029)) (node (lf 13724936101522781798484) (lf 122608163815484) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7822122132367603810436) (lf 14631067738) (lf 7453286336677250744356) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 14227767372) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060608667254972) (lf 122609640030288) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 103914386186381) (lf 131951059927056) (lf 7748479285549995622450) (lf 103914386186381)) (node (lf 11953940561512599404548) (lf 8265006136212335362102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925349) (lf 909832139095752740) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 8707610875103090622472) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 828737103596027912) (lf 155655)) (node (lf 778273) (lf 7822347307946563190800) (lf 8707809056576439468082) (lf 778273)) (node (lf 13356277897) (lf 7896134310629814681664) (lf 13356277897) (lf 13356277897)) (node (lf 7315693605) (lf 122606553301028) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3359055) (lf 8117396131735627300876) (lf 10268778629)) (node (lf 15503581351) (lf 981868287690899480) (lf 8117513256112264724548) (lf 15503581351)) (node (lf 53331750412305) (lf 8043744303011894837332) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 990896933328093234) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662170764) (lf 3195253) (lf 7305739396888977145876) (lf 87970662170764)) (node (lf 12013838485) (lf 9150566931048665137180) (lf 12013838485) (lf 12013838485)) (node (lf 5839151175) (lf 945830694914506760) (lf 5839151175) (lf 5839151175)) (node (lf 70926621122665) (lf 107759119622212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677893641) (lf 138546787221539) (lf 945846087204864036) (lf 1677893641)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715324264476) (lf 860288693830090772) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8658067577) (lf 122609640308818) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 8707745983091911983112) (lf 7158066364012550996100)) (node (lf 1564815) (lf 8265123208911926280208) (lf 882806687403638840) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 9298276011418640646208) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3342675) (lf 882782499758440460) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 8265105198911463276568) (lf 1062960569982255178) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 9150566962934502342742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194641) (lf 105015709139000) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161240211) (lf 3473791) (lf 846758101591228436) (lf 14161240211)) (node (lf 101717107957927) (lf 136351119769646) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 860277698176778252) (lf 8120868889) (lf 8120868889)) (node (lf 16980599019) (lf 990900782491205702) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 1117015860944044099) (lf 882796794214907942) (lf 1269787)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471708) (lf 1004418175557320724) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018049) (lf 129750157590623) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 1062924286098735112) (lf 10000375941)) (node (lf 12953329821) (lf 102264782405656) (lf 990893080876646456) (lf 12953329821)) (node (lf 59928551710789) (lf 1117010363385823308) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 882798991828877354) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3342685) (lf 8707854071681992327180) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 123155772080156) (lf 1062970466124005468) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 9298276037806919712880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 882808887433527356) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 13087473688) (lf 945837291111841812) (lf 10537312403)) (node (lf 12953526455) (lf 136351925076026) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439131) (lf 882782499154460684) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 990902981514461258) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 7895909104260166680592) (lf 990885382684540970) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 9298113871936450363438) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564941984) (lf 860285396368900132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 6567707497755597504520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 738667311682322444) (lf 11208302727)) (node (lf 1466531) (lf 8264925054926368129048) (lf 945859282820808764) (lf 1466531)) (node (lf 100344827939109294114897932) (lf 9150539936938691559502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314408012) (lf 105014769909802) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706443) (lf 3211625) (lf 7453250299084138692628) (lf 13892706443)) (node (lf 32439284424723) (lf 963856087936237596) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433429) (lf 860278797419986952) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 103361878417468) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 16107044931) (lf 6936804524210208047140) (lf 3691192343)) (node (lf 33539064422427) (lf 16107044940) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294557) (lf 122604942589964) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 6980100176) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 7822203192758487072784) (lf 846774594265645106) (lf 103914654638229)) (node (lf 14295801989) (lf 9150512902146787754038) (lf 14295801989) (lf 14295801989)) (node (lf 1925351) (lf 90166329475108) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 765686708812726280) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 7231970428395444469768) (lf 1106053)) (node (lf 1319067) (lf 8855364976076177129488) (lf 990889782341763122) (lf 1319067)) (node (lf 13289160840) (lf 7896161332227578953792) (lf 13289160840) (lf 13289160840)) (node (lf 15906676933) (lf 1004400584578973734) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 3539279) (lf 7231970430594467725324) (lf 10268844169)) (node (lf 12416508069) (lf 1134990677303197720) (lf 1062957271447568452) (lf 12416508069)) (node (lf 62127843418129) (lf 9298122900026426048596) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943823) (lf 1062954527366152242) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3342709) (lf 8117396136133673811988) (lf 3422724115)) (node (lf 12684927125) (lf 9298239962830412316700) (lf 12684927125) (lf 12684927125)) (node (lf 999917328870719638) (lf 105012488110088) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 1062972120760156228) (lf 8121131065) (lf 8121131065))) (node (node (lf 84626873552489231146975240) (lf 1008919579315667022) (lf 90167738761252) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 882810540257738772) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034801) (lf 1062970465587028060) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 8707773004689676255240) (lf 2483101701)) (node (lf 2214830105) (lf 9150666003643397701648) (lf 882806689819557944) (lf 2214830105)) (node (lf 129206509461643) (lf 1008919572671742028) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642343) (lf 91266445205542) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3277145) (lf 891789699013197836) (lf 13624369291)) (node (lf 129204361715851) (lf 9150566928849641881624) (lf 990907372917112912) (lf 129204361715851)) (node (lf 120410953392339) (lf 9298167937122211463254) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541484) (lf 1004418177973239864) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496403) (lf 10939924496) (lf 8117450179329202356244) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449786155032) (lf 1004393985764278284) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16846315707) (lf 108858631249990) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 83572547584016) (lf 1062940778772955174) (lf 10537361555)) (node (lf 516143) (lf 7822257252446690033710) (lf 516143) (lf 516143)) (node (lf 778327) (lf 81370840555540) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 6272523563778688778248) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3244349) (lf 6272559594774731063308) (lf 13221666949)) (node (lf 15100813465) (lf 116558433779736) (lf 882808886426894396) (lf 15100813465)) (node (lf 59928551710733) (lf 1117012562409111628) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 909832139498405930) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3440993) (lf 6789140490831622602772) (lf 85771571798154)) (node (lf 1071961176664260750) (lf 8264925057125391384604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433491) (lf 105014367084580) (lf 7852433491) (lf 7852433491)) (node (lf 1126035163082014898) (lf 1004413780195098684) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10537345173) (lf 11678277678) (lf 81371645739028) (lf 10537345173)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 122609103339594) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 102264245534736) (lf 8707809052178392956970) (lf 85837127537679366701088780)) (node (lf 680003) (lf 9150548926545760272430) (lf 680003) (lf 680003)) (node (lf 876645) (lf 860290893927120932) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 666607517010395144) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 747674510937079820) (lf 13356032135)) (node (lf 1315106069256880132) (lf 8264961083723387158552) (lf 1062952873401057340) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 8855401038958056620110) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 860290894866645042) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842263877932630150) (lf 3342697) (lf 765693308298412052) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1134992876326453276) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 860285394489851912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 1004411581708681284) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 16643981379) (lf 828752499174735908) (lf 10268893319)) (node (lf 67623924949019) (lf 119860592590926) (lf 67623924949019) (lf 67623924949019)) (node (lf 53332555767885) (lf 105012756643852) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 7785406544) (lf 2105535) (lf 2105535))) (node (node (lf 121508719763613) (lf 7084369458605781860368) (lf 8707746006181656166450) (lf 121508719763613)) (node (lf 47834057990151) (lf 7822284280641524072506) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 1004418176631062564) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 765686711228645384) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 8117414143935113560072) (lf 1138823)) (node (lf 1826977) (lf 8043735258429244735504) (lf 7231970454783723536440) (lf 1826977)) (node (lf 50033081294923) (lf 8265105220901695832128) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892455) (lf 882810541465698342) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3260753) (lf 7748479264659274694668) (lf 2885787659)) (node (lf 12349391012) (lf 8855364980474223640600) (lf 990900775847329862) (lf 12349391012)) (node (lf 12396716473473078771728) (lf 9298140914424935563348) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040714415) (lf 97864320278578) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570256915) (lf 3219847) (lf 7231970434992514236436) (lf 5570256915)) (node (lf 103366039732372) (lf 105564793733166) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510272597) (lf 1062924286098661384) (lf 6510272597) (lf 6510272597)) (node (lf 140754200477880) (lf 909835982755938374) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715631349909) (lf 1117009263874179107) (lf 765703201487142950) (lf 101715631349909)) (node (lf 12685107357) (lf 131956428636256) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 891794096455729172) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657969217) (lf 122610311397468) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1062924286098538504) (lf 4630618117)) (node (lf 2214797329) (lf 6862891440528599253016) (lf 8707773031077955321912) (lf 2214797329)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1621361843598311524) (lf 105014501474342) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 15944059559947) (lf 3391835) (lf 8707773006888699510796) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 95667980976156) (lf 1062970465587003472) (lf 1053937981793255562)) (node (lf 120410819158163) (lf 8855446081551400173658) (lf 120410819158163) (lf 120410819158163)) (node (lf 17181843694) (lf 101162049855544) (lf 17181843694) (lf 17181843694))) (node (node (lf 83418980732527781374738436) (lf 954852740864573456) (lf 7453376399873705295892) (lf 83418980732527781374738436)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 860285394758287372) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1062972120894373958) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 684626313297985552) (lf 828755795293700138) (lf 12550627475)) (node (lf 1564847) (lf 8265006131814288850990) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 1062972117538930708) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 7453115184498247565320) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 7231790286609372577804) (lf 2617319431)) (node (lf 8265006124671490523280) (lf 131951596797976) (lf 891816085681651772) (lf 8265006124671490523280)) (node (lf 59929625501773) (lf 1135030259721961548) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 945860936517435434) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3539297) (lf 6936723450620822208532) (lf 3154255887)) (node (lf 7583834159) (lf 7822257242551085383708) (lf 7583834159) (lf 7583834159)) (node (lf 64327135158341) (lf 630578720997998600) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 990896933999181884) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295441557) (lf 13087801408) (lf 990873289667346452) (lf 14295441557)) (node (lf 16711622809) (lf 131954281152576) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 122604942393356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910140) (lf 111063493148746) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85837127663781805736230924) (lf 116557896908816) (lf 1062942978333311018) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 9150593962542034059310) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1004410480049553444) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 8707529810309797806088) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 6936777489418304241676) (lf 1188963496369373188)) (node (lf 1876133) (lf 7896071238244798824472) (lf 8117477227315245695044) (lf 1876133)) (node (lf 1071978770998051014) (lf 8855419053356566134862) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554573168874) (lf 891817741525762098) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5435957261) (lf 3260781) (lf 801722102901522452) (lf 5435957261)) (node (lf 16308986035) (lf 9150512887853136592924) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 882810539452432392) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 107764957970500) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 927847087293972544) (lf 8117414159328276348964) (lf 14429642899)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555702301) (lf 738671709124853780) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 115461539561554) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 7896071233846752313360) (lf 909824986633027634) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 9298113878533520130106) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 105014367158308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 7748434226463977652232) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 6936804508817045258248) (lf 286725)) (node (lf 8117414155484147122316) (lf 1008885487811264528) (lf 97863514849330) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 9298276008120105762874) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 1062972118612672548) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778631) (lf 3375437) (lf 7231952416195958210572) (lf 10268778631)) (node (lf 10847144912192639614982) (lf 927825091357147160) (lf 107759119499332) (lf 10847144912192639614982)) (node (lf 62127843434573) (lf 9150666037728258162766) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 122607492530226) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 3457393) (lf 801722105317441556) (lf 720655664502898824)) (node (lf 12416606357) (lf 8043744272225569259548) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 1004413776705437704) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 990899676537126980) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 117658683621452) (lf 891802891542118436) (lf 1253401)) (node (lf 9224227824150620029082) (lf 136353669906516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 765693306889125908) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 1062972121699680338) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335435) (lf 3211569) (lf 882780299124572168) (lf 1335435)) (node (lf 1237135) (lf 8855401004873196158992) (lf 846777891995222072) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 9150593972437638709312) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6912794663) (lf 105014501179430) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3227987) (lf 7453367388276404027404) (lf 9597722763)) (node (lf 32438747488267) (lf 8855392002071987912728) (lf 1062958371496099910) (lf 32438747488267)) (node (lf 63228026216531) (lf 9298239993616737894484) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 1004410481391730744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161191059) (lf 3359103) (lf 8117414150532183326740) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 119858445107246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120885273) (lf 860268902083624972) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 945864786217418822) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 1008926174237950042) (lf 8707709970787567370278) (lf 828746454143238280)) (node (lf 139101174472861) (lf 138555109113976) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344028) (lf 122605479264276) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050817) (lf 7785480287) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3326265) (lf 990866691792273416) (lf 10000343173)) (node (lf 6510092321) (lf 9297861658262689251352) (lf 1062950674377605176) (lf 6510092321)) (node (lf 59928820162635) (lf 981902372551442508) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742763) (lf 860290894329774122) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474035109892) (lf 3244381) (lf 76973599227916) (lf 9887797112474035109892)) (node (lf 3154468879) (lf 116558702215196) (lf 990907374527807570) (lf 3154468879)) (node (lf 8043744303020015894674) (lf 9150666047623862812768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 101162855161912) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321931657363) (lf 1080943082922860560) (lf 909808495569223700) (lf 86321931657363)) (node (lf 12953526455) (lf 119859250413626) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 846753702135431180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 122609103142986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 8707746001783609655338) (lf 1286173)) (node (lf 1153027620231151800) (lf 9150512897748741242926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474209) (lf 1004393987374891044) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 8707493781512778776584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 666609718449569804) (lf 4765048839)) (node (lf 1351843) (lf 783709903146827800) (lf 103361072988220) (lf 1351843)) (node (lf 59928551661581) (lf 8043735292514105196622) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 122606955855914) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745239183) (lf 3309923) (lf 6789167512429386874900) (lf 11745239183)) (node (lf 167133283991568) (lf 9150449837458353291292) (lf 167133283991568) (lf 167133283991568)) (node (lf 6241820693) (lf 860277697908342792) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103172250566740) (lf 1062954528037240892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237015) (lf 15033720928) (lf 801730898994544676) (lf 1237015)) (node (lf 1531963) (lf 14362001484) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 120952655151184) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 136349106503696) (lf 8117414167024857743410) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990885) (lf 909817291058266148) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 6936741458422261956616) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 8117396129536604045320) (lf 155659)) (node (lf 221199) (lf 7896134284241535614992) (lf 945853786067976242) (lf 221199)) (node (lf 1622212) (lf 8043708263219759530048) (lf 1622212) (lf 1622212)) (node (lf 7852564549) (lf 860280998456541222) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3408207) (lf 828739304229896204) (lf 10268778629)) (node (lf 12282290311) (lf 1008889885857775640) (lf 8707809066472044118084) (lf 12282290311)) (node (lf 62127843434513) (lf 8265105231896812109908) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 1004423675128807474) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662170760) (lf 3228021) (lf 7453313349478921994260) (lf 87970662170760)) (node (lf 12685090981) (lf 9298140883638609985564) (lf 12685090981) (lf 12685090981)) (node (lf 135804116164807) (lf 1004418174752014344) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034805) (lf 122608700686404) (lf 8658034805) (lf 8658034805))) (node (node (lf 3825410069) (lf 138551552344140) (lf 990882084149657636) (lf 3825410069)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 1004403881905946644) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067569) (lf 120953259155548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3195187) (lf 882780301540491272) (lf 1089541)) (node (lf 1826959) (lf 8855419019271705673744) (lf 7748515317645549535288) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 954876376337989708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 990896932522786854) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3178841) (lf 8707745985290935238668) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 8855401009271242670104) (lf 945866979402203210) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 9298140915524447191126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969257) (lf 101161445752888) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161436819) (lf 3506559) (lf 7453367392674450538516) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967193) (lf 738667311078342668) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 990900776048754758) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1117024657037197347) (lf 891803991053746214) (lf 3959660571)) (node (lf 532543) (lf 8855256906177794457646) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 990873288258060308) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 129757338304620) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 74774576168968) (lf 11074117765)) (node (lf 15100813469) (lf 105563317338136) (lf 1062950674377801784) (lf 15100813469)) (node (lf 42336231399437) (lf 1135024762163740748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1004410480452206634) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3318163) (lf 1062926485121990668) (lf 702640716170477700)) (node (lf 131403384971431) (lf 131951865233436) (lf 129750157590632) (lf 131403384971431)) (node (lf 1744981) (lf 122604673818632) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 1004410481660166204) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 864780748853870616) (lf 990873288056635412) (lf 117108525670547)) (node (lf 12416639129) (lf 138550948364346) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180253) (lf 1004423676739420234) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 93465468338218) (lf 51129237020685)) (node (lf 565315) (lf 8043744282121173909550) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 1004400584444756004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260681) (lf 6789068426640514777096) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 738667312487628812) (lf 13355786375)) (node (lf 1351717) (lf 8855220865286147522584) (lf 990895279094595644) (lf 1351717)) (node (lf 1695823) (lf 9298113889528636407886) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 122606955954218) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745222791) (lf 3228009) (lf 765693305882492948) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 981870486714155036) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045637) (lf 1004393985495842824) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 122608163913788) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838675991) (lf 16107724912) (lf 828752496758816804) (lf 5838675991)) (node (lf 67624059232299) (lf 16643981388) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605901) (lf 1062954524816015372) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 14966128720) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 7895990169053459496976) (lf 882803388868755506) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 9150539923744552026166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 122606553006116) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 8117333079141820743688) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7453331357280361742344) (lf 1138821)) (node (lf 1319063) (lf 9150512881256066826256) (lf 1062947375842918450) (lf 1319063)) (node (lf 1622152) (lf 8855392024062220468288) (lf 1622152) (lf 1622152)) (node (lf 15906676901) (lf 860288695038050342) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187977) (lf 3178833) (lf 7305757406889440149516) (lf 1187977)) (node (lf 11208532105) (lf 7896134288639582126104) (lf 107759925002308) (lf 11208532105)) (node (lf 62128917192721) (lf 8265123246295321624660) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 1062972119552196658) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3252619) (lf 828743702276407316) (lf 5570207763)) (node (lf 103366442500260) (lf 9298275991627431346204) (lf 103366442500260) (lf 103366442500260)) (node (lf 1108007568553951382) (lf 74773770788872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 107764958265412) (lf 8121032761) (lf 8121032761))) (node (node (lf 84122774184073) (lf 1117005968225271886) (lf 1062939679261524004) (lf 84122774184073)) (node (lf 1423205656265465914) (lf 131956025983066) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 121510733455517) (lf 882786897200971796) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034785) (lf 1062972122370768988) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 909801899304763400) (lf 4630585349)) (node (lf 2214830097) (lf 9298239956233342550032) (lf 891813886658396216) (lf 2214830097)) (node (lf 129207314768011) (lf 1080977167783411788) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196226605860044900) (lf 122606687420454) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624500363) (lf 3293529) (lf 909804095912099852) (lf 13624500363)) (node (lf 129205167022219) (lf 8855446045267516456984) (lf 115455700910160) (lf 129205167022219)) (node (lf 133605092925651) (lf 9150666042126304673878) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541484) (lf 990896933730746424) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496389) (lf 13087408144) (lf 882786897804951572) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248285167640) (lf 860280996711710732) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250203) (lf 122608834904134) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 6420151563962208682000) (lf 1062940778773151782) (lf 10537361547)) (node (lf 1581247) (lf 9297996778346138517550) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 122605479460884) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 6789032397843495747592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3277117) (lf 6567707499954620760076) (lf 13221798021)) (node (lf 12953329809) (lf 117657945423896) (lf 8117450201319434911804) (lf 12953329809)) (node (lf 51132727140421) (lf 1135026961187029068) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 105014769614890) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 3473761) (lf 6936714443421567451156) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 9297942725255005323292) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 108864469721158) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867123) (lf 103360469008444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117108525703317) (lf 11677491246) (lf 8707809040083765051412) (lf 117108525703317)) (node (lf 16711688377) (lf 117660629778496) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 909804096918732812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653501) (lf 1062960575552520266) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 8707854088174666743850) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8265123225404600696878) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1004406082002976804) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 7748299118475156291592) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3227975) (lf 765688907835981836) (lf 1122313)) (node (lf 1315106069256880132) (lf 7084387477402337886232) (lf 103361878491196) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 882810542271004722) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3178861) (lf 6936777493816350752788) (lf 1187857)) (node (lf 12282388627) (lf 7822347314543632957468) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 1004400582565707784) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 909834889686761540) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 16644595832) (lf 7305757420083579682852) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 123159127523406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 76973599350796) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 14966227024) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 8855256889685120040976) (lf 882803391284674610) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 8265006138411358617658) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925283) (lf 990896932388569124) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 6789203534629336137736) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 846751503716155400) (lf 1204359)) (node (lf 1269911) (lf 8265096187314162008080) (lf 7453331383668640809016) (lf 1269911)) (node (lf 58829174317131) (lf 8855401031261475225664) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449944167) (lf 1004410480183771174) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3293521) (lf 8117414146134136815628) (lf 5033271307)) (node (lf 11141415048) (lf 9150512885654113337368) (lf 108858631127110) (lf 11141415048)) (node (lf 12396716473473078755344) (lf 8855446078252865290324) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8855513644349823500462) (lf 122607492825138) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 3391869) (lf 7305757411287486660628) (lf 5570453523)) (node (lf 103366442385556) (lf 11677564974) (lf 103366442385556) (lf 103366442385556)) (node (lf 8120885333) (lf 1062972116733624328) (lf 8120885333) (lf 8120885333)) (node (lf 16712122552) (lf 1004413780866187334) (lf 16712122552) (lf 16712122552))) (node (node (lf 101715094446217) (lf 1008923975214694486) (lf 801732000922091558) (lf 101715094446217)) (node (lf 16980091067) (lf 136354475212896) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 129755190755432) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 74774575972360) (lf 2483200005)) (node (lf 4362346521) (lf 7084252369413516525592) (lf 909828287583830072) (lf 4362346521)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621361844068098150) (lf 91267250511910) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 42333143965709) (lf 3440987) (lf 945832893065330700) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 102265050841116) (lf 120954064437328) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181843692) (lf 122607895380024) (lf 17181843692) (lf 17181843692))) (node (node (lf 10182981046451145187346) (lf 954870333050617872) (lf 891794097059708948) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 105565599039546) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 801717705861644300) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 108864469893190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 7600743184681767469072) (lf 846770193803214890) (lf 14698111123)) (node (lf 1581121) (lf 9150449847353957941294) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 105013293514772) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 630578719991365640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 7453151215494289850380) (lf 4764803079)) (node (lf 303139) (lf 136349643374616) (lf 891816087292264508) (lf 303139)) (node (lf 51132727140365) (lf 1117024657037197388) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930667) (lf 1004418177033715754) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3162467) (lf 747678908983590932) (lf 5301739535)) (node (lf 7583686673) (lf 8264979100320919928860) (lf 7583686673) (lf 7583686673)) (node (lf 46734814781461) (lf 1004379691844468744) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 1004423675799896124) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312389) (lf 1335372) (lf 1062930883168501780) (lf 10537312389)) (node (lf 12953526425) (lf 136352327729216) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 111058459811914) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86322065875085) (lf 117657408552976) (lf 828760195756130354) (lf 86322065875085)) (node (lf 1613893) (lf 9150666020136072118318) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 891817740586237988) (lf 876611) (lf 876611)) (node (lf 3375377) (lf 666607519426314248) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188963496839159814) (lf 3195211) (lf 801717704855011340) (lf 1188963496839159814)) (node (lf 1368103) (lf 8265006119719660945432) (lf 909834883848290372) (lf 1368103)) (node (lf 999912930287337614) (lf 9150566958536455831630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554371817700) (lf 891810589130145842) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5435957257) (lf 3309933) (lf 7748434233061047418900) (lf 5435957257)) (node (lf 133603213598867) (lf 7896161312436369653788) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960574963908) (lf 882780300131205128) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577880247) (lf 107758515519556) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 846766896878944292) (lf 12282159239)) (node (lf 103916399583387) (lf 117661971955796) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 1004392886789505044) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 115455701016658) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 8265006115321614434320) (lf 909824988243640370) (lf 6936696433977169445004)) (node (lf 14430101703) (lf 8265105217603160948794) (lf 14430101703) (lf 14430101703)) (node (lf 1876069) (lf 90166933577764) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 8117369107938839773192) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p37346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102aa17c26d0e621cac180542d81de03ac01643e7879e0f9a2e6c59b0b99280e2488a02a857135427684e9226550a639785990ebd13261ee84c8a84f0ef40739320a84b08e41c79423835e075aa10c23b11ba507e0eb87f990ca1fe2a0ec09504a20682a0dc7310709506629685290a3e2ab2a0bc68f0d1a17f27ecd4171fb207440e98fb09fb33f640e68fc2a82f3f447dc81cf2039505689d84d72521504e3b787770eb550461e7804102824efc1f344c98da61322a07d40515a150362de8701080a1462a05cdc31f1a137c78d44c9825e1322a04d409162215d457954098af2160c62d540787b6196c2fe540596be0e3c5a6438787720e1aa01c215043e0682411c85b1045500602b83eea7ff049c26553fd9bf613446fa53fb860200b415881c107114fe62dd85bd098918ae317862b0f110bc613282f0a7ef0b7c5df53f587ba049c26453f38e620e1a9b3c7a326cd4fc63d383c8a7df0f7426453ed8c46017c31e807d27d723cc3e8c8cf0fa14fa61db8253074a0f221c4c3b907114f9e1dc873107114f9632d80b7057d0b5e1de82d6a7c70edc12683c4a7c3181431e53df84c6027415453dd85a64f6e34d86970bf914de286853687c70f3c1f153d984c6027415745d18f5e17421e6c7b307994f5e30283e6a7ab099c14a8333052549f622f845b089249f29e9c0fd01fe3eda9e8cc5318c2159462c53cf82f2145a9e6c03d278d4f2e10a821f03454f2613180a5055d4f1e30583e890df233c43753c5842a087c0d453c3822e00fc270932d27834c9c0a047ef919e1fba9dfc8710fe3216c3f844818b7203a424053bd876e1ecc12d83c8a7771ecc12d83caa7730e9c9dbc7a707954ed63c983c2a76716c43cd84970b894ec61e784590c160f929d7c609275b00d413a53ab8c121d1433753a98c1a4e9e3238263013a4d2415693a5a61220129d1c6c509da04540a082f1274304443f3539fa7061e843c4539d87b216fc2de840a81b3096406c53998f664e629cdc18d09da0502416c0a50559044648d882c8217044410c810aa73316e412d85d0835703a408441a7834e085c0d55397825e1332194c3b306514e5601b83e500f24e4e3e58868a72300dc1f2538f815a10ea9c6c1bb036e10ea9c5c5bd030200b40da82309407125c2458a02904b24a44125389843608b408441d58b6217140ea938791a61fd649087f4a70b05e40d453838e5a1cac2fe538184ae0366073810e81ab035400b80d8a6ff02b421e537da6fa4a249bb927aa6fb4df4227844d21894df69568467216d40c6813903d089a40c29bdc3b707994de60d88546a6ef115422690a88ecb16fc0798764a6eb02b421f53738e6612ec2ac5371a04e40f42338fbea6df4dbc944846521894dbe231846921514db686092bd08ce4a1246cc86311b623629b5c257021d4da6026931300594d9e3468788841316e42ce85cc840f081c10a8208a69b17849a6866ea6cb13d408a8142a6c7189c03383fca6c309440d4535f84ea4d7603d935b900e1f2e48e87caa6b31a4c35d53578a7a1cf42d5427784be201413b4723894213fa38fc7230ede1c7a9aac1fd01ad4d4e47d8808a6a31d0c234866ea69f1d6433e534d91ee246c46f534b8e8613cc372534984be00ec13c53478c8a19aa9a2c6470cd54d0e3a2866ca6830f9499fc66f267b21ac47dc91711f54cee08280cea6731d1437247bf8f7e244437253378e0a060c199487d90fa246c43353358336065c11853338c1e010427a83e8a66317e42f383eea65f138408b8142a65b184413c532b8e0a060c28b532982864c9e40587ed92061fb2992c6910d754c8e10c821705ae1dfc19a53218d260b5a98fc72f0ab14c7605580ce8f87087410b85170f1212dc32c85fc8d7f16e42e8467187b61f0a336c6710baa19b235cc6b90ee21afa98dc64508a219ba3e1c65b016e10f23ddc6030f961f443dd87c3121a23cc37185db0c794c661849106a62f1ce41c253158bb218ea988c007000a4c42989c123024208c2985c82d1236242a408d30b10211d9634e848085ab0ef416a47638ec61db43b252fd8012000c97e53118d8a0bc2987c1770696068297bc5bf090121ee467887a90334bdc40c4873923621f23dbc7b710e54c3600380010c4a0a1297fc007000a4bfa985c91b11d54c2648d8818908f05e411847c78f8e211a8e0c6470c8a4702454c7bf11514c1e0048001260b188c1fd53038c7a23b63dd88eca60318f42ed86dca5ff0da436282f290671efc41948758f7621d297ec64508554bee388863ca5f321f497bc91b11ed204e48e881285a30ef416852efa5de41b297ac91b10214bce418881d922e2072978c6250c794bbe30c90ac8fc7235c340c9090fc506060be8181005919f634085e50cf94bb60bf817b005905ce0ba817300590f2e1db83ca81171cbc0dd85588107020c045802ca5d714ac294851d15614ba684680f9201d4b9e35886ad249d4b965498c5b0a4a3132971c1b7037610fa970c6030e261b72011c269004617c414952df84320884102427584be09d296ec7750eda06e41c352db8d5a1ac493a52d98eea1dcc96bc07100e608c24f9c2dd05c227ca96ad2d50a52147c65452d5997e147465652d380a20fba829c3cf09d60f8a7d9cfb325a600c401a9052a5a73ecc7e5803b1f613ece0198039007e3eca968c2470785) (ReplayFast.packedGroup 6 0x54e488885e828f054c0a3802ca9671ecca5154b185a20b5c34b82bea95f203c43854ad844e0682a55c729083a151aa54c0970215529e0708474a94b1cec2ae54a384a60d7c9bd53958aba156c25a85ac8de31c9c0d783b10afe1e4411d85b111a2234c42487f512220de41bb81d703b21d343a59395013a191c3628115017e19ac47b93090222237c15682f10de21a2447254a181260944083549f82ee0ccaa4ec04d01a10bfe39a81bd05fe0e2aa4dc74d124b1fe4492549981d2043aa4bc1b30e520de2a4ac1b30a8d524e0bb8334a92310042fe5461a8c21712a47c24f0d7d52360dd855aa917088408454898492055c1005487838a1cec2ad548587fe11faa41c77f0a3152061bc82a505a951fe3f28862a8fb039c16a459f8b3e51b246cc8d90b8951ee0229479815a035aa3bc1d9270e1712a3ac72f0ab551ce12a86bea8e309642e7546f84b21afaa36c24f0b9d51ae34982d4a8d31a7416a5467915221b2a32c7250a89518e11381a8a8c31d3448888d2879b0edc1e6545f90de2002411c823100551760a581a4a8b71f144685415849a4dea035c06900d608c29fdc25326f54f7610988e6a7af1a4424153cd8c1e51129e3c3ff0a3124ae392892aa7871a4435e53b5808251129d1c69305a54e6e42888dca72b1d2c304874c8f8709ac3e1539184da4fea9bcc60f04ed4d061e79340a603180c9805377877a4f729b7c2652745075611d81d4a6db0f3c9ca5367a85650529b2c03327354d2e304934aa6a3184499c532d8c124d42991d36f26d917362dc85cca633119c9e65305806e4f5a968c72d26cd0fbe1ed83eea0a70ebc9da493184be4f0a497c3cf278d24b61e79390905b192c416492b8b664de2494c21b264524861e89304923f00fc996491d888e4dda48dc04126c9245e37b871892131e843af48db8c0e09d2467c315263109c612f82708557098c15542af84c60aba156c263055910be1e9842e8b8b16c42e243f787a20fda1fec3d107f90cae1d9832a850f0984143428384c20a0a142c261050910ae1e9842a864f0ecc193432587660c92166c3b5059909ce12f82728553098c15442f384ca0bca177c26505dd23061d792d087870ebc1e143e5879e0f92432c04120a50f861e783e087d30f3c1f444af87aa12ba1fcc3d107f10fee1e883fa89570f5425544b387aa12ca256c3d50959150e2d985428a8f16cc2a344738b6e11ca3ffc8650ffd2146432885090832194420421391b6084a3fbc8db0fed216e46d88c08fcb236c3f247f391b61fca009c85b002520ae42d882a901f216c40747dd90b61f723e9c85b0fa520de42d88368f83233c3e048cb919e232a45bc8cf116d227e467889e8fb7233c3ed48ab919e22aa483c909120d224e48488929223248448f48bd924222f2444c9211111212e490884a91cb24a447247c592521f1245dc92911752236494888c909324a44244839925220e2481c9031221232648188c8916b240c45a48579206215a422c9031089231e48b88c69137245c44d4881922e220242ac91710a920a648b88288faf245c3eb48b1923a22c244cc91d1131210e48e8842904f247441348df9236237a3dac91b0f69228e48d88a28ed724b43b5492792621daa474c92b0ed5239e497876a91cb249c3b545e191ca1782471c8e30bc1238647085e091bf237c2f0480391d21782400c8e70bc1084e40082128fff200c10947fb8ffe084a3e2c7fb0425004e3e280128f831f0400947bd8f7a004a3dcc7b900251ed63da801284f3097c3048278a8b3015427e945286ef0ec41bb437987620de22a2c5b30a8911d62db847488530f4c214442d87a610b2213c3d3084d12c61ea84b0a8730f5ca1c54358b7650d2a0dc3b928354c7e2dd931e8ba316e42e853f1876e4fc21e6c25b07994b4e1eb92d2a8030f5ca0053cf8b7a4f3aa03c26b280d4fce1dc93f2a7ff0f749ff53e986aa4fa29d9c24527654f2632593c8a71b0f6c9c6538f87b64e3a9cbc6d3272d4dd61ed9374a6670f3c99954578c1a4d22104c24f04114dfe1ed937ea6c70f449b1533180a24cc29b9c5bb26e54c861de9320a62f0ee498b408b8b32022a169c3bd05a50b661de82d8857309ac15c42bd84d60af215dc26b057551561ed92d28aab16ec2aa545387ae0fba220c3db088110ee1ed843a88730f6c21c447f8b7e11fa23ec5bf08f9120e2df848286630eec198433587760cd219bc3bb066d13161ee84c487170ee41c5438587720e121c1c3b907050a4e1348292857f09ac15f44cd87ba1332263c3dd098d146e2de851a8a3316f428c45178b7a145a197c3bb065d0cce1dd8332860309b418042c184d60b02205c3d9081510f61ed843c887f0f6c21f44cb87ba132a289c5bd0a2514562de8514878f0edc1e343c9876e0f221e2c3b7078915762dd855c8ab316ec2ac45578b76155a2adc5bb0ab54b8e1ed92e28b9716e42e545c98b7217222e7c5b90b9d50c61ec9430a7f30f749fc53e584d64f929dcc24d27714cae2de932aa66f0eec99b54518d261af2a27c90b0dc51ff63fe8212a89b01041f3544b828624669df83e6907b246441e5449a8821b8aa23c251021d5116371944387ce51064378912a87f0454a08543d849a0f2aa1dc7ef122518be317871aa87318541f754378ce619d42fe543583864c7aa19c06d00ea1052a18c0750c62)) (q (ReplayFast.packedGroup 6 0x181c719562183fa0eaab0fc18f028158762768e3cac371c4427686e2ac331c443715617838e1cf41d5561587262cfab07ce331c7a1c44b07835b076e2d7ab09c80b12061b7ab08c3bb077a0edc5d4833f14c9583e5f0829cabf31b14afc8e12ac1b045c08a8e2b2c12384ab05c527095d58261dc83bb2c0f04bc3698300ac0b194433b55f987720eec36086c3060204bc71555df8e2a1b8a707c6472bbe383aaf9c8fb0cd157b60018005055e4bcc17955c58e7a19da676c5490b552f86afc95fb1c1e57cc70b83b90eea0eec3c183b71c6633b46c0830d062a38f438d8e131c361c4ca07836917c205545fc833b14bd33b6ae281331c6657cc70b82290eea086c3c18e3d0e36180c38995ed19da0684b01c18b14bd57b6af98e17077a13b41e08e1b0612384c36295ed0dc6242c08893112c030cec52f8b2d01260b6c4f355c582665714afe95f31c2e1dd41dd8783076e2cc419f871b16bd5716af995c4abfb0edc52755fb87720ef4aec55f9abf60c5471e95f31c2e08a410d95fd1c661c4cafc8a5f01320682affc18b136957f6af995d0abf734cc70d95f31c2e086c11183b72bf636040ff81cd07822b02afdce3d2be6385c3ba87831c661c6c38983b9076e503cafc815514bd57e61dd83b72bef2d7c19d8b3cabe70c4c6c083051c260c3c70d83b906b20a6c67695f32bea383c1b4818d149957d61dc83bd297157ce7198e3d1c361df43c387750d6e38e43ae95f18d5657be3a28ba4abdb1b1408a95eb05e220d408887ef121605041a086e2abd70cf419d95e6abd350ec0a055e7828250ec37155e58c02578e355866aabc3027406355df87720ef43218645058202dc71155dd86d24f6632393d8abb71854ae455d981560ae2aebc03f02824c9c13a55d58c464f82ae9c6c9023e12baae8c7750f061c72ae7c2752b9b1b8cae5c903101557260259452ab8f1b1437155c58452086c0d255c38eea1e0c38c55c182ba0692adfc3b10e4e2392adec83910b956ee1f095b9a95e09d2adbc26b04d20b4aadac7b129451b463d486b68d9b1b4436655b38e4e1d32ad8c03f04e156be05f823703b156b63b78518ab571dc435f55a98d7e569e10c92f6ab4b194c33b54d581c25352ad1c8a90bc156860bc81a2ab3f1dbcacec77f0d6d566e12983c4ab3300d4308959780fa4d6e9ad8274ab2b017401b807d27260f8aac9c1c50e761562ac8c7a10e39563e3d5871cab1b038c072802cab1716743d5946c86ef06bc3938376aa3b096ca8e55898ac6107424292a8ab0f1dc496c82d68de71bcc0b8832aab0b095cabd558387262d2aac0c35326f5213641e884caaff161ca4d557d8c260f9aabdc3570f5a4deaa4dc393293555e6976802d05ee0ccaabbc1810a314e0604b9380a6d302ac1359368aaeb02ac06b5573967655c619f816d0dda0caa927d571249e1c5496755718e221c5c929556f94b655b62968b82aad7149c2968c8e86f306bc1c9872706f1235646a9569907a0c9259bcb371736159c5694b378aca15fc565416f82da05bc59b41b5836a07faab3c52f25c904b60968129046155963328ba6aac729843328a5caac312d4289555f82a200b2aaec52914a9556e2bd857d0aea2c12aaccc5b151e14b4620555786a61dc49bd5555874a4edaaa9c015003a035aaa8c24f0b3a172aaa7d54f1466121450b554f8926122464254ed81e21a44a76554d83720e22aa5c76d0d7955260ab81a2a9eb0af434a94f4aa8f12442458c38aa7354e46635545aa8a331c51a848d190d5516aa28497091e3212aa2ca330916285a079c69d01e6120aaa1c40d053d550620682a2aa7f02ac9f3553d81d254ee04b810ea7cf194c15e43a187424f9a1bcc84906f152563949494aa73317c2428c86aa6f54dc5198a350922282aa9bd5370926125c62f5537998e125462d55358296056c0165533808a033aa98c4b50a2d549634e9524aa5f1864a2c552d8e4a1d32a87d50f03ad2c46a968b110b0e316aa96c57f0af62bcaa95c89311ad54a60c18518a8c31e44a305527a85a0b5aa92c0f305ad548e0dc8202aa431d949f29468a8bb51740d481a702b605caa2ec085011a05cca2e802caa3f1ffc44a551d8f66173aa8dc76d0ee254662ad951784424bda600c7270e4a3002a8ac34d26f6544e3b787712a0d544649281d8aa1f1fdc427549b835e1c9ca4d81d8aa1b18141f2454786f2151c42d884eaa1708842ad550991da2382a82c28905a60b443bf9504aa0f0a2416b9505844e0cd2a81c4b5265551a60799468aa03030ca7fc7dd10e120863e08820a9fb23b443454bb849e52eaa7dc051287153e6023806b005953de110810ea9eb196c97b54f384b21742a78c25929df1e9435f54ed8806120aa75c3ff081d53a60ec94e78fee218aa72d4af07cd4e2e10c86be8f7b08641e5459f8f4a167a0b5c0cd271505a60b5816905e220cc3de54bd835e52f2a71c1b5036e00b2a70c27f054152f61c994bca76f095c9db54df917a223a9f3c1b927cd5376063866f29b71f7448054d98dfa1e22a6bc41d29ab1a2c23946cd8d9a1e22a69c24d0f620f2aa68c63d299f23b440354cd8ee20b5aa65c03d018d532639c8388a98f09240d454c5835e0e3c0ec54c38afe1e442e254c18ef20e22a5fc1af297b1c9c1bc54bb8f5e173aa5cc6530575211e2de8846a96f1ec435e54b58e9a) (q (ReplayFast.packedGroup 6 0x388c70e82c11de23c2c6ec8f110c4621ec67e80352c6921ee70e8ef10c460a6475186ab0e2609cca6786388583388c70e82c11ed621ec6ef8f392cd23874b388f3890f73dac43d8e030086248468d82991d8209d43898d81900e23b4aea49218086188c3628265079e017cb318e270f6e237c1f383e507f613bc26e846f083e3e4c7c18f570a92383a43dcf6b0d8a3ccc4908ce70c4609941e78d811bca59846e4864710f62002490c7870eea1e0c1de83b705321adc6e8871b0d561c4c5ef8c2b012e0b6c51a42c19c460b046fe8e91008658244908f7c85830f3c70e82c11bbe39f479c825f0086582479386c309ba09d4402880d101621bc4819305125e1b94b37866311bd0b0674a96090582380c7c1804312431374b0e42c1ac12188c1e783b907760ef47998df10d86137449082930bda17bc1808025024a0b046bd8dc90082098c323945f07cd24861e783b907760ef402c801d003e01b41808ce70bea4c1416088671b92098c4904f338086097c31183cf04ea4de4406880710de23b41f383e52baa18ec36c866111bd3a5670e8e771cfa373474a80431e6609d2711ce231e163dae7b58dfcace702ac1604f9f8bda18749bf846f07f53dae0218f9f04ea203443793b11ed5596604e80c29c47388c704966f2ce63c44355965904e559ce70e80432ce2346c79c82991d82236c40388ed0e2e5752b38c0432c6a59be70e83bb077a1874311829300da340ab36c0432cd709d4406886f07c9388e70e8e22acd3010c13a880d100e1f4443788ed07ce1aac1dd83bd0c76190430e829300b214b403e4d81806e188c02f844d07ca219c43888690f6e1f4c6c0566787fa5996293807c90f700dc311805f10f61f4443783fd00fa14841f34e27806a389a799c6231e65598e01a880511b559861dc83bd2cbf196c05b82c0ac6b09d4799c80711da3c86355863a9c473c5c79f8e090086388a713d64f10e1388e311805f04ea201440688070f6e1f446c0c8ed07fa01f4293863c99eb2f8470e83b907760ef46c085e30bfe17942f386190c2a0a4c02c801d003e01b4160830119ea0fac7118f3f1f4a3a6c7048fab1cda0f443118265006a191c13a88050f6e237c1fe86c90a164fbc7c44e2387720eec18083bd0582389c73e8dcd1d22390c74a83d10c46097c01a864704ea20143db88df07fa1b0c7114e2787720eec18082290f060994362851927de389c7998f2109aa3c9a799c71107720ef416086232c6a18f46e4892111d5389e3628f331bfa3df401a850d09aa047c13a8e27095d248631183d112415976223866a92431edc46f89210c96191c237843d1ead3456402827299eb348468d8d031a2a339c6788cf50c8e0f44311871104be1b14b2dd5090c795966a67863aacaf191c46f56358c4618f447a880f2c713c867998ddf1cfa3cfc01a86c50e221b8cae588da9b03360404c96349b032f843c18e1d045214646c0877504363c8438386bf2acf5924624956715153c863c18e1d045214643ba821b1e420a6439086bf25c95956b248a8b2ca714bc6245651952630266048beaac9f203c46d564d8032514ab25c7b504ed592628592e50a46149c5474c0986760cfc60456358452086c0d180552c6a514a6c0cbe11b023c82b23c1151c5e5916a1d9364ac8714bc6544e2f8c0638bab20c115028158fe1fe84af2c7b22a443c563b8c0e5346a6888daac7300d446d56378a4a32fab1ac229043658ce0ae81a29e43387420b4ead803a034a6c0cd811c3a0a6414b8f211ed63ab46f586230e2e58a6303863d27db58a447a4ebb8a4e14bc5124a339452271c2928a329d13180c38893ec9c7316dc0708212937326e419e89ba9c67063403e4e2f8d8a586a713c8ab1019388e28593ef1d1136066c08e1d87760ef4318c63100ea0a4a6c0c77504361afc6c087830e32105c04b82992a9e384e70987170e2a3e92709cebb0e223b12707c3bb077a10e421d85ed003a0a4a6c0c787045a0eec1de84830802100c1494d338ca24dd25f0c77d0446384c6c08e0f1c5e2f8470e80551c4e38cc22e845f088a38e46998e230c2a02b43289453087e13ec2ac4e339c2636045f08e1d0eea086c70785cf1c4e015471782290f0638cca29815d09f6145c2e18c49151e149c71ec71925c938ce5f08e1d1c4e383c3be87870eea185471986b51c721d6c3548c611c1e38bc3a18e3c9b8b00740684be19c1e38bc5f084571c4d2f867078e2f17c213bc71e4be197c23714b18c0430c2656eab17c80f04e9383e5f08dc51c1e3874309804304ea203443783e51c1e38747138e131b02116c2218d331c4658b60268e2b83f251e2707ce271c2636043c387750f060154a2c84fd287238f42f28e391c661ad43548e0f08c2111c6998e2326ea1524715871909aa1c446524e0f9c4e384c6c084fd00aa50e471c8e330d52383ca2c85ff17c23714b15c66b120258a64078272ac4f2014406880910e61f6c47d842b0186123c3355625832601f2b11c80d0fb6031ab0ed4e504e9583e31183f69c275874709560d8a924dd2afcc0a50c9610b270dc6ab0cd1384eb068be11b8a00fcb128805101a202c08887ef1206050c0a096231c2638f270bc7ef2c3d384eb0782392bf21b9437183950f260d0470d83c31c2e2184181883d1c2655c4178562397c2588c6e2562597c2371401f82752c47) (ReplayFast.packedGroup 6 0x372467d8e0312422ee4372890b114612c429e93751bca02943258d36977317d42f3873d0cfd248667d8e032c12003c4908d7b060e0c2c6e88dd50bea3bf46e48df109ba1b0c6a18bb90dc5350e48a882b1216013477e8dc900461df41118d370c9637940568d330ab207e406880f7265934de9848efd1b9234dc0114cfb8bea3bf46e496091be2137436180230c8e33ec00789211af60c2c6ea87450dca242c9848d37858a0ab267dc5f51dfa372432396091be213743618d371af60c2c6ea87450dca350c48788ab11f612c467d93aa9a6f17d4b048df109ba1b0c69b89130dca1cf46a24d378d8634da6a2c3b9076e1d143a18dd52c4237da6a1c8ff0cde11646f54d3789be22ac43784b1266633ee29e844d26ea3792531ca63061a5874b048309060a33ec69b8ea31b1a3acc750804109ea510c7cf4d3799f60c24531830d2c3a582469b8d4b1d9657ec7c18e4a9a6f34dc6938d912bf63e0c6c24d378eea19743be875d1a6e357c08b84f50082350c6a24d5f876e57ec6af8e470e8a0f045b04d5f822e1b0c27a804100460ef41db82c51abe57ac58e4d5f87760ef458c4d439f3e385c4894d379abe3b64afd8f831cb933ee18283091aea3bac76295fb1f0639b2531cd032c22587c5318d6f060a3b041848ee72bf63e0c7344a63ac3a298c67d83051a8533ee1848d452bea3e0c69b4bbf8e361c4ca074a63abea58241dc87750f060edc1868309060a298c6c28e5d1c8a391c0208bbf265e1c6c732871328092efe08b86c309ea1f9c3f688a310da12c4999853d1a6639542218e5694c7008c1dc83bd076e298c6c68ea109ea0b145918b1d1636141c1c8838f165e168455e4a639f06364476c804109ea1b0c08b8d91004608a410d83bb077a0b145df81a119f6062cafe95eb14c52efe3ba83bb0f060ef41db871b1dc21c4c5df96011761587e78895f51c960c241828ecb1f063a8ab0ecd0300460ef41db961d0c1e18246ec8f1106120c14afa8ecb1d463dac725561d9a063c5c305961180460ef41db8e091f560c2418295f51dd63b147b58e6c9a07340c30986111e2d57b626b961ea7d7010c13a5379804a00640695353803200940684fa587d236a699e866a9a074de46d48d031b66010cb048f7d1f4a4d4c13a53e1822650429bccd031e154d4e36184e1022e2014406880b11461fbc48184af0282149c37153398c8e19bc1c993c89f3f138436193389b53389c2fa8307061636a46a58f9f1d454cb616283c105c53e7e77e8e4b1d963e0e01183bd076e3dae16283c1163936a6b048da90e112ee601183bd076e0f04162961102ba2ee27abc2c505c93bf61dc83bd2ce536a627484d31f11340e77e80431b520c1c46d880711da008c3128d029e671c4c3714da99dfa58247998da909a63cfe02194e511b53cce77e804311b6203443784eb07cd3bf6139880711da008c312863b0d623bf2796c3b9077a194cb394f278c8e4cb2778c53f08593b4601283009cfb4d4c3354e518c461aa431d4e1d8c46366a709c07b27d618ea6fec7170c79366e358863a9aa30da4af64d218c4618ea67ac6bd021a1ac407e8a1494cb0b7c1708a6499af045c0a04be18676274a490c115022e3734b048df09083027404f8e4b2cc23bda384c0432c39008e67a8be10e12008a411c64b10464f22384c2971c3a105236cc7d300f91a1619f834116610eb6321867a823317b433f402399ea008c08c86070c0a376208ccf0b0c2637f2011ccf517c2008c08c8f0b008609d4406886f07ce13a47d242ef8bda19da160c8ed27c104665f08cf50046097c1608d211de20f3c0218275100a203440387b702221f4443788ed12424c1426784f509de13747098d5127c218ec384870d0db2237c342811900be599a08cc33917c238741d68cd72bea366c72883070622192473e8ed1124e0da442082f305de04641954d519c3a0eec1de861d0c460a4c6cd8f2d06b2005402c801f02ca01ec07c81f91aa1384e70e83bb077a340c30e86230526366c7968f27002a016400f95992c12061c18b81fb02c9340e70993e092430b04011804304ea201c47683bb077a59bc490806d0526178c2f68f330c75248670e8d030e222482778c273100e23b45f08e1d19ea3bc479cc62325f53cce350867a9bbf23b431c4d2197c233d401193ed1a4233d478b4d2197c2387479f86230c762f8467a82c10046188c0218275101a21bc1f387d1100a1edc6ef86a107760ef4690806d05263a562f185ed0cf5389e1dc83bb1c4704941804ddf80be21ec29083fc99cf0b8416f8bb880473764ae18dfd0046339c70e8ddf1c4e388c6e84e279c3a0a6420a4e0f8ca24dfa673cdfd11e621bc7078d7b11d638243db8e1d1bbe188c1e7877d04460eec1de84e9260a0f9c1f08ce7000200f4983806d05320ff469682931ba2142c2f78f9f0e264fd46f2855d083a326a707c04107ce13d470440239c3a377c31183cf07760ef42678e0f19ce01b414c82931ba2388c47588f30f6e21bc1f38001007a34b47cf8de5004601046bd402387760ef403682930bde008c13483b9008e054401683011b9a09940558dc90c96237c3628e089c4757543898e089c1f188c02f84cf079e4c1443387b707fa21a447688710fa600dcb3295d49b0313ac6bd4d1b86ba1c8267ec4f5287d24860218d8104e921ee02f807c8583)))) (q (q (ReplayFast.packedGroup 6 0x123450d4a8b95165a063c287730d7959f60fc80d4a5ab16ec2df938f2c4e35b42338fa2944b16e42de85bf25aa28945028485141d4b562de85bf25aa12342498c30a5ab16e42de85bf18e612246244a8b8b7216f42df968115163dbc5018c73091e2892545ca8b01ee59f404a8d190b7616f4115821d0b7e068c96a8f0f082a00dca188e3700ba01e43e988712d065994646968789a63e02b41c4cf07ce183c7d452d58b7a16ec2dc8ca9188e1dcc3c0871925aa32340ab84fd160e15f47c8567d951608ac2dc85bd043a16ec2df968318e6312420e8f55271e10e4b1380951ada17947d1846908ce59f47c85683ad0216f42df9683091612446185683951608ac10e80952d06068ab42c4f51f515a0e54596810f3616f42dd85bf2d064e3c7aa9687083a5a142b08567187a055c57656858b7e16ec9c78f552d0e107405d81330b7a3e440fc968515d95a1e05d81330b7a16fc61885631f2207e457c968583620752b41d67515151f363eb87ccad0316e42de85bf196231d4625967f890a3dbab3ecf0f28b2068ab3ac22f043a59d2b3dc22f0b7a08742df848b092e59d45075679845e16e42de821d0b7e31cc658848f144a59d604a810895171e143b996750d6e16fc2de8a970b762aacb138a8aaceb16f43c2822f155e59e46b696751a320a6416b8a6905ba0d4c53e56798b7e16f454b85bb15564e3c545ca8b2cef10747aa5675817608bc2de821d00ee041c07c89c0ace700c407c9671a6b60202b33c5f50cfd350626784d32cca358a698d6671ada18146bc84e90e2259bca2280431a8234c2b37c5bd0b761b043618d632bab049c2664d418c0a0c346a086c52baa1b8cb34c90311e1599e6b686051a56010427583e710d223b46bc87112ba959962de85bb2cb9598e27a8d78acbb049c263564b87ba4e5a56ec63b15ba01eab1acd55286234d2b13c5bb0b7e588e3288438ac4316e42dd87590b45575630285bd0b7e57546aa943125e234d2b0fc73b038a0e2253bc395072629dab0ec60f1216244c088886f26220f9a7d2c6450c163e92b0bc6c70e4e0bca1b1c25306c64deab08c26904ce0a72b05c39f27e558263d48720869f0d3c19a53a1822a1b140a093a105e5522ea7e863a9d770854a454a339d7628cab00c6032c3557f61b382be99f71fbc4558cfaabd7019c14255c58d425712778c09f08a63bc2aefc09f0c8a589aacec7a929cb567438c5405895e00341fe53eb86f60afa9e0c6112c4609d2996c5d10cf94ca638885309dfb17042d64ee7839a4cba76cc53f187d3b06329867e9d67194c33d4e91839a4ca413a4e698ca210f2544ca890a5e3102732c6dd1cbb199431b4e578e2218da72ac65b087d389e3008e511c2f533c13a4e09901e515a701c09f08aa030a6fbc5a30b5a06ec2ae4df18c8a1aa4b2e4dd1813e19146e84deb9016240cb0d4de59f3e073448987ef265d3756311863c8f73204c3dc4dd188aa10aa6e6d3c128ad37263f881409b2302d405b83889b1b102c03784189b0300ec01a8fba9a07047c1798d0304e935ee14282e7105220526bac02501ad34f62a493fe966b0bcc48d82ed87261b92140c2ed050202846af86130086133ca7242ed8502133c05089211cee365418e81151e2e1b14176428185022cd2693c6110d8a09d41788d038222201259acd4b166a340c1de8b229a0757ec5fecbfd1c950bb601f861105d92cd66ca84ed1e2d0a0668180a112420a0469384eb1aea248469e81150c26010c59a4d6f8f8a2172140c28109d613a46df4281abf60a046c295fb1c86045430980431cda2cd636282ed84ea0ee41db880d10161fbc48181432c2e1b92140c2811d220a9e3098f3e85032cd401183b9077a2d1459182ed054e184c02183cf04c20a04b254b3587762cd26a1c11f1a85357e30993ea9a8b184c3844d438d9212c269bce3911cd34b622686450cdd340e490831c9807003c1794bfd858a008a5fac6510cfd2b7616f8284814324846ec8d2d01422b72571cc03180a159c5714add9b9a340c6bd8add2bf637225dac90311f92b7670484e90d8a183c6ea877d07721dd41b48d37000a047c6f88add0dca244c43783e9176a07e40b0875f17f92ed66ea83690efa0ee43ba821b176a13e46fb875f0b9e2b8c2be8c04976b008c1dc83bd058a2ed256ec3b9076e1d1c6fb81f909f22b741ca8bf49a6f0da436282f3106a20c408888ab103a242c37287450e8e380c6fb93c91bca34cc29e8549096237c2681c133063920de179883710052fbe088885294c70e545a740a1924237645318dd11b9a2fbc1dc83b7062235ec704811500821b1468189130fde050c0e380a10755340e307804107720edc372873d1a6e0eaa050ce090d8a183c020873d00c3510c372401384c20284030801297df0c446c04a6394c613a47044a6394c6183c7044a639b9a298c6bd80230646340c08f8df11bd62fbc70483390eea086c1dd878309f237dc2e7871d0e2a170c5f94d039c12008c1918d0297df0ce43ba83bb0f06382438e871517dd340e36282f10222242caef4a6382660ce418d49219a06298c4908e089a6f071ca2549219a065824531961d1a5a37644908e271af60ee41dd8301022637c426e86c317732ee437180411a6e21b41f34d3780821fb44548cfbac1605025dcc04109ba510a490d6091be2137436185f51dfa) (ReplayFast.packedGroup 6 0x16ec7c8875b09b614fc3a18c9ca87f4bf47c08fa90a0e19745878f5515161dec3b985b90f0216ec38c8ee509fa3e443ad853f0e8633142918cc09dcb3b9497ec5071f5218241eb8b0f1eaa19141e98ab3151608ac2de821d0b764e5cadd8e931b6e09943628115287e133c27b8f91034611449a5840d1216244c79b887311be1fbc1f992fd028150fe2dd85bd098e4fe43ecc5e72c99141e3ec8ab302ba141a3dfc7bf10d9141e7d485071f2256e4787860f0fb2133c2de85bb1b6e5a1c1ee9397287e3a4ab43c5071f2256e428287d88233178c08c55b98fb23e8cb5e84f71dcb5a647c04507961e3d54559822b0b7208742df85071e1e3b940d1840d1ede3cdc9b6c4450b8611c461a4ee58a0e3c3c5878f55151656ec7c0853f2d0e11147b745078abe1f645878f5515660f7c225815d1e1e3ea426785bd0b7636dc283804126660f749cb88711d261fc4b2047d98fb235b47d185bd0b763b947c083dd272e599426393f91d2636dc00c81130d82179c7d4936d1f2213cca298f0f0c1e50429b6c5b90b7653ec9b685a30b4a3c3c39e81c70c1e1b94a1d891a9dcb1f646b68fa30b7216ec7d486c31dca3e44a7d85a30b4a3c3c39e81c703f2183c26e8db700825a2c0a24ee59f522c3c7aa8a8b0a7e136cb5a4c9989163262700c1410fda21b41f147d99f463ea43ec8f911dca5accb328f812d7a3c3c26e8b0f1eaa5ae47008611007656e4b5d56bd8c2a5162b5dc44f07d156e601d86112b715ae6b328f810d862c3c7aa8ab30b7216ec02994391e1e113c01e860f09ba0fa443689030dca1cf40aa85a6ad6b16e42dd8c970ee61e0438c852319355ace77296a982ba2aca772cfa90b7a16ec6db80391dca4db4b1096a907ba4e5c27b8e931e1e04546e49332ad5358847c085052d332acc545822b043a5aa40d15621817653762dc821d044a16ec2d2962103fd4db62de85bb099e13d42708f0f1f0250e400c84c69dcb2c3c7aa84491edd1f667d48b0f1eaa027c22996b31dca36dc0e780c70fb21fb4a6e4ee5ad662c3c7aa84530abe3ea404f85bb2d323c3c30784ef2d2a21c43ee80c703a63b949b68f810a7e13fc5c056b3807200f46db96991e1d5a8e0ae9664ad332c3c7aa8453151656ec7c0853f2d0f1dcc2dc87810b761c6462885bb0a463152addc4fb2cc9537601c81cf09e605129b6d66509f60c542678f0f1c0200f430795ba961f2c3c7c0933f8b7a16ec2df843b087200942fa84cc9b9337244384b0f8b7616fc587938f1ad9306607b936c961f2accb4c8db702aa2c3a5e6cc19194e0b745e64b0f95665a646db96271f46537499f8f912d0e057454585bb161e0c547724b0f8e92074c58284a3161d5a1eb4c8db72c4e4cfca6e877b0ee61d8618a8760a67f5a646db962707aa16e42dd968703f65a8c2d2873d099e13f499f8f0ead4716e42dd85a8ad0f3e8cb568e670c8e3b94b4396b7099e5acc27e8f0f1f524c6499e93aaad0f1dec3b9875ca9bb5ab4733809d15665a646db96271f46191c2dc85bb1c02183401d968702ba5ad4b5c85a50e7a3e8c0e396a329b95ae6b5a815d2d6f16e42dd85a2ad6b3b947d180bb0ef61dcc10e82251f221d84102874903a62b4ab59c46908ce3e4427e8f0ead0f5a646db96271f4616e42dd968708d2119c7c88f0f03f65ac627e85a4ad0f00ecb138fa30c1a5ab473396872d5f1f6c4068274ad5b16ec2df96ab816e196c22056878076589c7d196592d0e3c3cb558d1901f63dbab55ca8b2d5314342068f36ad0f0f54b43803b0c1a56e498c5699ad325a7eb138fa2ad335a6401c811702660f545598a8b045608740d1850d09ae3cdc09e87ed081a21b498c8f0ead333ea40e78f91038e04cc5598a8b04560874270969f0346143479b840d1ede3c3c22c9698ad3f16e42dd873d0b515a4e2dc85bb2d221074b4956918b7216fcb484ab395665a7c7b756a38b7216ec2d185a51f461dec3b996a31e1e5a947aa84551ada5a9e0fe875cad4b16ec2df843b0872005c2f29452ad474b542268f54ad3f1e143b985b90d6a5a7cb508a8f090e2adab50c48509162a42b4fc5b90b7e2a6cb4eca8709222a72b4dc9030db92aceb138f5515161dcc2dc87810b7e5a6c38c8ab3083a5a4654d8523153d2ace2dc85bb15662a2c3b987810e325a42b4dca8b0ee616e43c087192c915a662de85bb0082183c999887110da1fc448181410dca044c08b86c1099a3e02b4bc5bd0b76592ab4ac46507d15a4e55996918a462ad2b47c1412d1750ec372567f8ef61dcc3ad567b843a08942dd8ab50ace15845228aa907520584101541d8aca158c54a4ebf8ef61dcc1d4875e951750745458ebf0ee616f43c08fa90e361c54558533f8b7616fc9c784390876589c6b686430bda00747d1939d1e6e0f4430592d5267e4c62b3bc22b043a02540d455c18b7a16ec2dc8ca90b7e31cc624938f2ced5076a0e822b043a2a2cae056798b7a16ec6238565189d50762dc85bd0b7659fca0e8f912cf232a42b48c48acf33e442de85bb0aea158462356758b7a16fcb3c967b18ea59d42468a26a83b59fc545822b0b7216ec2d185a52d165a147878f6f144a5074b46c77b0ee651640fd86150eb95a2e2de8a56ad0f13747d4567f8b7216f42df8c65191e59fc61e5685ad0e5a146db5687acca5a1ab44c8b110d15a0e2de85bf18ca)) (q (ReplayFast.packedGroup 6 0x316c0ab856715e53ea62dd8c549f4710ac19b8f5508a656ec25387110b7216ec7c6853f18a216f42dd8523188d3e4638887171d913d562538f611f021c447aa4f818ee61e0438c4f558b723d1c22f85c318b53cde2de85bf0c4a188c71294311e3d2fc6a8f8472935317742ec9404895312a41fa87b4917f16f42df86250c461c8e70f94311de90cde21584a70ee61e0438c88bf1df63c6c27287110e463d5470f8f371c3e08ac2dc85bd0f0216ec64d8cad197e26a427f8525272e2ad473d8337033e2fc41918ea69e6f1894130871109ca180c1e9853f1e0a59947788f370d823dba7aacf1b0e22139430183d30b7a16ec2df94311dea188c7aa853f1e0a0f749cb96651de239ec79b86c104ca3dbe46f944e9eab16e42de85bb195a32fc292809915691c8e2538f1b09ca1e043b987190b7a16fc68080310e46387ca1884148e473c6c38886030c4a017431e88f311e21f44481807d193a1c8c27f48bf8f021dcc38c842b094e3d543888f0f117d3d562538f550c4a188c7724f55894e138c7b087810ee61c6445f8f551de217bc7b783f1081d3dbe2de85bf1b1a3d0a7aac5b90b7a16ec27f8f8d0a7e325c2918c8c9e1f00f430285b90b76176c31286231dca3c3c27784ff2d2a326c650886d0aca5a6a787c03d2cca133ca2496949dcb16f42df8e4128623d0a45fc465007a18141e785bd0b7622fc7b084e32d2a219c4398ee51e1e0f749cb96651d3e099446f8c551e6f16e42de85bf0846321463b85670a4a2bf40ab96909e1f16ec27f8f8d0a7e326a778c5bd0b765752772c5bd0b7617743608ef12baa3e3245fc03d0c0a16e42dd84ef2d2a21b448188bf09fe326c65085650dcd22fe27786050e4716f42dd8127099a1b04371442b894e16f42dd8f4f1f3a027c301842b099e22fc7728f090e463dec1ee93971d1e1b1438894448e473d3c04f842b094e3e7445f87231dcb129c7ce86030ee61e04add8f7b0e321c4450f83d30b7216f42dd85bf1cce14347989431081a38c4689826100ba18f447588f30f6a1f44254963700f9399e2de85bb0b7e37266568c77083a313245fc4cf143e0004002803d00623c2468995bb081a3dec79886c30a1a58fa215cf9d1e9e59947bd842b007a22fc784442b9f3a59947bd86c3094e180c7a7809f1cce37247498f0909ba113c2de85bb0b7e30f461f8c2f07d212a4211842b10cd3a4e02a94389ccf59947bd8f9708aa3e7425387730f021c6426a8711188522fe26a88be9b93097c1328dfb061a3a3a50fc5bd0b7e18943118a1d9c6250c4798442b90e60f4c21587b511be01641fa8dc88adb16e42dd856d1ccd22fe7b4809f07a616f42df8a1f143a22fc7984a1d9ed202ec11785bd043a16ec2df9431081a38c40848d1304c20174b41803101f601ec50e87c909521ed250fcf69017608bc2dc85bd043a323c2868f31081a042450f8d129ccf15e46284e3d8c0e4d226e4c61d273a3cc26dbc5bb0b7e4e3a6b6c7b7114612bc25685db083a0fda68cc749189d327664c85b90b7a324c2928ca0993316e42de8a8b8a5e55aa50fc0fb143d22fe286847118c921f6033862707f52146361968b265d129e2538f0f10a24b547aa84431edd129e7b78851094e35b42248461117d129e42884a70ee616f43c085bb0b7e4e3c7aa8447088a3e8c7c894fb09ee2a2c38c887d1f02346420e840d1e6e1434ae08c198a5e31da545c4a709fa2a2a587c4c727f2007c2f7939c951706346db48519516129c2dc85bd10a12a2e25381870ee616e42de87811c7922feb4f8f5490a3149cb2940138d8a1fc430783cf1236045437286e3046a06c4b0b82f305e215cc2a2839302da22fc461883d10a21ffcab88013297d21f625387730b7216f43c085bb0e32141cb1b8cac8a0f16e42de85bb0a4e590a253cb0f1eaa141c3228c9d1e1e11342538f9115163e0429f84d915663ea436184b1001e0014216887d125d2ace2268645114e22a4440886d085a000c4974a8b894e3e442838b0f1eaa3274787844d0b7a16ec1ee93971d262a2c6db804109e204546e4892e95175a8c55944a79932129c7c084f92b7236da253cb0f1eaa129c0528e6704d6027c6b6809b001632642838c9d1e1e182c2268ab315163b946db815702b6143479b83d92a6a01bc68c8c1901a13b96253800f00063b9443887f11932133c0a044a79dca219c4398c99099e141c5878f55193a3c3c2268645085a50fc6db95b9094e3e02adccc9d1e1e010477288710fe2326426785bd0b760f749cb96411d25129e2538f6ea87f5aa464c53e180de4e72772cc99099e141c64e8f0f0c162c3c7aa844d07c132662838c9d1e1e182c32e87850ee616f42dd8f6f0d6a3b9464c943f094e3e04b3284c727c236da253c507193a3c3c3058b0f1eaa113454584a9094e56e468c968510ce0f82b42c507193a3c3c3058b0f1eaa113432283d30b7a16fc439842b08e23cdca18806f1c6e4e74130861d11bd56e62838c9d1e1e182c5878f55089a19141e985bd0b7e00dc496886710e610ac2388f37286238dc130805d0f6950fe7728507161e3d542df84250d5a31aa772cc9d2d0a3c3a64ec5b90b7650fc64e85a30b4a5a3477252fd8ef61dcc2dc85bb0b465a9c2d24c998b7e16ec63385b9192e1e143b98f6f0d6a326264ed43f25fa3e047d485070cba2c3c7aa877b0ee6) (q (ReplayFast.packedGroup 6 0x161498c49018c8e098c3008901079e200c50f8f7b09ba1b0ca2f93189203191c13186011e0a22fc4808f08900310ac400490187aa11a43a186c32699200625387111001200e1e784ef1e4e4cf498c48019f3a129cb5684a88bbf191c1318601079e0f94433886b11be23ec31a866a895311a43008f1b1cde00f41f2864710d623ecaf1442b8176129c3b987812d4a13f438c85df1f3a11a42548f9d0b7216f41128fa925ca522421545dfad4a02ec25384a90f021dcc38c877b09fa1d6c25387850d6e08bc2dc821d0b7e0434aa28f690e861aac66644a986263e4219bc009000e02ec2538dbd1c0e0cdc30285df1e290cde25380071b7a0024703933f1f0e5ab473584a9017616ec2df84390c86177c78a803d066e219c1f384dd1f5d0cde13183368bbf16ec2df84390bca5ab4a2c8f971cd61dec3b985b9043a08942dd8faf0eb60c5418683891dd2081474b83690e8e2b8a254c5bd0b7e1894311956a866f0f5419b88de894b13f4b524009800e589c2538e3d100e23b4303800700123d547908dbc80131e143b986b7094e002471e880911f6201401d860704be16f42dd85bf267e10ec21c809b003a190c2f6939d094a1aacaf18b8f172e2de44b684691ef612a479844a5901e181c12f8f871e7a0f543118803066f1b0c7d74009894e002427e85bb0b7e10ec21c801d0bda4e7420740099c7a202447d880d0fb600ec30385b90b7616fc21d85a50b4610e404d81c70e7a190c06080fd1c363dca003c4a7066e1294003825f0c0e00ec0048e3d0bbe20043bd87730eba5ada400c5b90b7626ba2efc80d10de133c27e83e71df63c5422a8645013e513cb0b84cf09fa58fa004c4a71c7a202c481880d10de0024b5e803b0c0e513c2dc85bb0b4a168c0e3873d0bbe367c7a58f610d86137437245df9c7a201401d860704be16ec2df8efb1e0a22fc78d83d3013e1b0c46f93c10842107c5ba4009894e133cb5e803b0c0e00241f38871101e38f2004c03b0c0e22fc78d871129a1001e19b84a50bbe00f400396bd2ca63c6a003c4a70f0a1dcc35b803d005e513c48080071bea590478240079002180401e8009000e3bec45f864508aa578c47b88df2d071b0c78d48018c0200c400085b90b7a13f47558de919d6191422a86ab081a578c6f1862310013aae30c9400900314344008cb092035a1470345df866e1294a2784a70bbe24047558f871c0e1b0c02984d52d065a1678a964189fa5902b41c7110c065112b2dc3151dd1590e08f82f2aa0311c443e4eab866e1dcc48084a5094e08743c095012ca6113c6f4831507963b541898eab0e36590ab29c7732d7a08746ee831507960c5476784a70ee61e04189871b1d4e590e1e0871316bd54063b984a712021e04388871916dd53fe2dc85bb0b4616a426781c707d253fc0634901866e12942ef8faf12023d827d2ce0d1ddf0c5477749019f4a113c4804fa5ad7a3c6a480c09f094e18147bb83e501fa54022efc4a5066e129c3c287730cba1adc2ef8901099e13f47b08fa51e352406a278f8d0d5616f42dd8b85171e128c5cb45df8f0a1dcc32e86b7094e0cdc252944f0bbe24047a58de900a61aacb208efb09ba2e12b20c61928a5240625386010c8a1154b2087dd1202578ab20c455013e16e42dd80c7038e1692aeac5b90b7621c443587dd2ba926be0fd85a48bbf129c19b84a5099e13f44d786010bb2177c3228efb0d564c646d4c7111bbe21a24d7c337094a13f426784a70c02513c4d78f4b1df60f5435584671b524c624d7c7810ee60cdc252871909fa133c3c2865d0d6e129ca2783d308aa3e943008f05117e1b0c38895e30d5623dc4d788de9f4b11543558fa4ac7f0f4c402880d10de5aec7828f1b117e1b0c46f56378c023ddc77296219be211c447b88731ba1585e2dc85bb101a20243ed95d591f6031c33781c70e7a169aae0c62500ba0a12adcc3150eb955ae79e94311c75547e30286031e3552fe32982bea89f13e4b3254498c96237aa1fc6250c4650166e394311bc5367e22783e499eb53fc1f244a59b4612946d384711b4e02ec2538785045e1dcc10e85bf19e9360e13288df0d8a370a579c4a70ee616e42de87811b861c6438892e4900323dc47c87b711da0ff42918636894b368c05d822f045616e410e8d9f094a36642068ce50346369c08480fb089226f45128525140d1b5e7aa8dc30d861c44b2d44a5866e368c57985bf0b7a367ca188d8304c20f4c2538f550c0a00f4227940507ca21bcb108dbd0c8a200436093f91b5a129436b5405894e368c227803d0c0a3d5426783e910d223b497d8dc2a65f1aac33346d79b46129c2df85bd1b3e50c46c182611eaa113c01e860507d221bc1e9880110d623ec43488ed0d56199c31b86d71b853e8e253822b0ee616e42de821d0f0216ec7d14af39b3e129c11587730b7216f410e87810b762bcc6cc840d1f47068c6e187190e2232fc656852515692bce6e1809f089e00f4253860507ca219c439842910d223b47aa87730b721e042dd87110e3218dc65f848b1b4d0cde05d821d044a0cdc6d88da304022bca7aac5bd0b7e18943118d832862367a579c4531b86129c3b985b90f021c643888fa908572bcc2b38c5a866f10ac19b8f551f46114cadd87730f0216ec38c92d5265e14fc2688c9aa65f3e342728c42a5ab16e42de8fa925ca) (ReplayFast.packedGroup 6 0x38b4a188f2a977f1eec03e4b758ba6176c7994af38b7a16fc682943119dd20de2de85bf1d5250c470c427784be20dc46f800504ed2b8e2de85bf2c6926c697a87c8935f17d42f3867e935316f42df943e934702ac15e498d89b2112c76c490180ba565a400c50d195912a66e1898d0b76001c69584a91b7a34cc6d183d3094e0b046bf860704be3d546d388011b32185448088e111da263e3038d9a920312a46de87850ee6190c35e867a900316ec6998da30c0e1b5e02184432cd512a60038d2b0b7616fc25482c11afe097c25386071b4e1b5c7aa8dc3131a0f4c47088ed0d52395a3b0c5bb0b7e02b422046d78c8a191c6d196ad1b1112a69c78da2866f542431d42c18ec212a40278337094e1dec11285bb0b7e370c3018801271e368c1e989011b7a0c3c1a9830506b20a6c1ad8d931b160e1c672826505823664a1c86d71f46108457942c19b8600dc388898d0c0616e42dd9445281e133c16085a2920319743b085bf095216ec6e1938f1b46200425387730f021c64388830f120126362de85bb0d861b14493cdad2c96362a400c4a70ec212a419b87730f021c6c6e18d8f0e26180c02785b90b7a16ec2df938f1b460f4c4008dbd0c8a24040fe85a501aa035c0558d8904c61b5c6cc844d2cee4b9236bc4f70dae36b2480cdbd1b861dec3b985bb0b7e364c3ae87451916331420e8c629003370c6c787130c063d5402785b90b7620040fe83192d2e36b436182c10b4619f426786a111c71b8c401d6690c710b063018f550e7a168436f94fb121a0b046cc48018ef61dcc2dc821d044a16ec2d480d70eb202ac6c983c90712503a3b0c4a9009e0cdc13784a70ee616e410e82250f0216eca2781f90ec2589cb5e8315061a0c4c2d285a901ae547c38d960b0792133c39e801d01563e44a078fa51db6392476a86c30dce0f54131864b1216237c30e8623273a3b4a3b0c337095207e43bd87730b7216ecadc85a88d4f23ac31b44a9866e001c25387730f0234ac2548d730c021d846aa8d792cde200438c87110d561a9a400cd79094e1d846aa944f1ac61dcc2de87810e321c4428687dd89aa324a3b0c4a91ae6129c6bc85bf0b7a50c469a87dd0c02513c6b183d52cde13543b0890b10021c4436e48018b7216ec39e87450b4e07ec6a447dd8c4a1804a278d6307aa133c27e8d4f1af21c44b37876110ce23ac4858e6507c11d8631282610c02237c1b386451a765ab46ac46a78c46513c6b183d50b7a133c2868637134623ac3db88a31352237a254cd312d7a353a1b3c2630c02595a19bc77b0ee60cdc1b3876106ce0cdc25486a71f5e3e743a48eee8d4f1a9c3a187472cb51a9e7cb8745062a3b7a254c367066e1e143b986b7094e1e04189871b09521aac7d78ec30e262e9a254c6a70b7216ec66184a919911a9e7cb8f9d1d721aac3898ccc8953158c9e84367866e001c253877b0ee616f42dd85bf1a563d546de8db10c02370c3ad8743271e368c1e9864508a226344c78c570a7e36b49cb8d8b0d8a238c47d932e866f001c19b85bb1a5634cc6d183d3009e36c42538f550c2e1dcc3c08dc30c060d9c184830f1b16363c38d82650d8a1c4c25483a90cfa1a9c33f44a98e26180c1e98f550b72035ca048b1101564b846c4944912150d9e00383371b8634ac0278db10ef6087411282031b26035c0558d89071212a41b38d8a8d4f1a8432195090c711a8e0b080d48bbf158c66244a99b86129c3bd8773043a08943c08309060a080c6c983891b1e0f245df43678ef61dcc2dc821d044a16ec1c6874706d2080c3af8ae2866f0c543bd87730ebe1e143b986bd0cf9001e003962706ce0cdc00384a70ef61dcc3c08dc30e321c442548db10eb611a43a18c628953370c38896ad1b12191c1318f550c020f6c25484cf0bbe13dc6d683d50d863dba2efc4cf0b7a16ec6cc8505079e4c649cb88671b06362a254d6ad1b121804b528d99007a2004252c4e907cd0d9e19b8009000e5ab425383671b9612946fd84a91bba56ec6fa93fd1c1a180438886c31e4e2ed44d744a990063832252d6ad1b96191c04e8601094a377401e842b88ce26c21b3c4a7066e180400396ad0b7616fc21584a9289e24041b38e4f117e3c14131864707aa238443a843b087200742f6939d1dea14341fe936300be387c14b8d0086cf129c0038337085612a4480944f2d5a0d9c2ef84d31cbd177eb5685df1cdd197e32f86368bbf180401e846707ca21b448196ad0b7216ec38886dd0e8a1cf472481fb0b510d9e25383370c0200f42338007085612a41f2886b11f621c43ee886726120f3c480855f0ee616bc3c085bb04c6027432385df27b2030c9a095e10cd6237c38c83b106ce30040d78393046e1a8c353862103ae1fe44934901a89e17744808b750d861b241868e9e96eb180401e84672d5a397c04e89b1a6821cf4a7f4901a89e5a0c78248018c8e0274233803d2ba912a621584a72d5a20044808e4f007a398c234860109c60f944368903095239bc4d7c7430db912a63608ef11cbe1b0c25449018856129cb5689af0d823bc448084a989523e724d7c8010856129c300877b0ee61e043ad8719136226bc7878a1e935f0f3c3238263135e237c7ce886709d24c624d8c64704c6180445f8f091e3611a43a189b1269926be233803d079e191c13188e311be4d343eb88672bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x24b274bc05128f134ee2708d3a9d03027432382ac9ccf183c1f34e5f8a9210fa2fcc5fb0bf2060401684070a31394e382952886531bb41944e418156029c16a4e3b8b8a54ac23a4e3183761562716c24f0b9538a612495489c4b1dfc3bc86d5282d388614783349c3f092c07282309c3718941424e198b7e03a41184e158472090c11f89b29c231c1cb2a4cb3918e229a55cd2eb15724bac2908cb29bd7196c05b8599087d378e34a85fc9b97037c247868708e9371e05582be9b5b1dc43bc875a9b271e8438c43638f5a0d8a6c5c24d079136260d68221290135e611c94c49ac70b844f14d55867a0cec55c4d49888e11c461b47d98fb2131a69dc03f10a134d67b096ad1cdd34c636282f0998714fc2298aee995b589c7cb84611ed1326e2de85bb0afa159c6234b0f8b7216f42dd8aed160e158c5844b0d914612ba579c50d2ba5287e1bd8332885700241f8840f0856389400487730f022c3c69a8af31c621c6450f8b0d16eb53ec97e4af3885638945798008961f10ac7128009161e2bcc7184b0f800e04cc05d842b1c4a00243b98781161e38eca6e8719143e2c32587c0070ec210ac712845500121dcc3c08719143e310c586c4f7161a399a215c00907a222fcb568e1104c636dc69a80070ec22c3cb138e3b0c02191c21596a509ee390471681170a1a1b0cad184ae88575ab470896271c76191c6db8d35013a001c01c842b1c3d2c3e6db8d35000e04cc71885b9043a08946db8d350402073c71485c308be2bc2586c50d1c592bce2dc85bf26da38a2571c25f123e4e944164a1f8e2239023b0c761133b13ac2768f1a8ec3133c3b085e70c324fe457180090ec2133c2f393f9133a185497e96a509ae287a3b0c4cf0ec2012ca1c92d32d4a13b47b08d792c6e3eba50fc6071ac63d2c7b296211f0d1d8626780090b7a16ec3b092d3143e59342634a1f943e343c2708d24943f04cc7d98a1f15c7135c6fa4a1f8c0e06349ad887a933b139c26b8f7a8ec3133ca0045f183fe1d742d340098012180c772400995c60f5c7728a1f133a133c3b089a9058217c40048af3006606346564ae38e462674267800915e61d844d482c10be20634a08499d8ec226a4755899d001210524cecee515c630043b089a905821384571899d18012b8e2de85bb161d26761ea871107b2287c2df85bd28621dcc3c08719117e18f42df8c6d0b76326c4ce800915e622fc47588f311be21bc21193051c4a5a9439149a98b7a16fca02476180122bcc01a860704ea3b9430388bf100e23b497d47238b7a16fc39145f1822e04542f88c010da626a22f8c5bd0b76044c08b84cd1801002600485f10b7a16fc7728603143e1d84a18840d1c3e1c442748ae302660b046618dc695c73b942748a1f276a12a250fc5bd0b761b0c3628c01272e26a23b0ca1f1bc6097c710806d1dca180c00485f30be217bc2f688bf161a34c400384a915c6011c778876118023c7c1ea88df0c96394c055802d022604945ba89a89a63287c6f18ee5007e180c6f5827499930ea406a4b0d91d6180c45f92fa943f0a5c7104009a7c2388400482971bc5002658689a90c0e097cb4b8c0107aa4f8445f8d311ca600245718db71e3e192c77286c311be3452004cb0d1352287c41b86072d2e3004004803b199134c658689a90c0e5a5c60093e11c4201b41348d31000e12a45718047024a02ac01683d71dea010c13a880d10de34ec26983e89a775ab478f84431e4934c658689a92d2e300450f8837007e181c664c275101a1fbc662c1172bd9327627086e2961b4f84710806d0f0a08bc115878105d6287c1998293161a0b525bad6ad1e3e0f4c055811104ca237c17986432bf92c36710829706360c5c099800715c602ac0fb80972a652ad63038e17131d287e9f08d3a935316f42df8cc892a3572c13a48bf8c4618945ba8ee512a222fc6988d83058226a24a8cb0d0c46189477287110f021dcc38c8b7512a22ad42548359155213f450f4ab5961a188c3128ee50e221e043b9871916ea254464e8359143e13dc5544a1f8b762ad42dc8ab9143e59eca0e4c9d961a188c3128ee50e222dd42e985db0dc6244c3f789511802045c9b28d0515e60a6c4d44b0d9a9218943118d5518021e043b9871916ea3274772871112a21dec2dd8007058212a457189a9062205846c188bf09fa36dc50f875f1e6e14fc96a8b0d0b0e33126c1c7110ba6176c6614d558c461894772871116ea174c2ed8d49058212a44d495bb198622fa6a4c6230c4a3b945ba8951031a2bcc69888bf081a34ee14c8e209a631c442e985db2769341601f814099df21ac47d8666999b07e42d24b758c46189477286230c4a135427284ed1802287ca2784a892a3188c3128ccd1802254426a8ee492a318943118ccd180220dc4a882c1135212a40038ae30ba6176c2dc85bb1e7e22fc6db8f371dca2dd448589151146203c13a8005096214fc50f81f92d6133364a882c1135212a43128623106e1c5c2e985db2b76599477288bf099e330e021944492a3189431188370e2e1e043b98721045616f410e85bb0b7e04cc0c781a512a2330c08b811518024e5c664ce8128623852661c22b043a04cc0d286230c4a20dc0c787810ee61c8438b85b9157216f4558851d0b76174c2ed85bf2c925a4c79b938f15c63b9401c8cadabd2586a600c5bd0b7e) (ReplayFast.packedGroup 6 0x1a0c5b680d3091202acaa5810104fe0a6414487e10fbe2cec41e888d02da0cec19584730f8a0c9492291bd0c421bbc322837104ed47264f282db16561a745bc89e505b62cac04c8a5d008a2db406984892a960a64144924706762cea5f8d445013201140698bf12a95345694486b125292fc614c964d288a0a24b3b9529067e560ca4442a988f609bc14f8d1516ba279416d8b2b0d3a0b3ca5580a316f209bc15185e50bfe10641f58b8516da4dfc24491cf1fda47248e996390c8a4b94af988088147191c595869d16f2037c137829f05122cec5ae8243075e0a8c2ff868316da12241ac8a5d02da0aa42db882d055a028c5f854ab93ca52ac7f980ff23a152ae4f28b5d05b62cac34e8b79295655a62448b6c9a2b09bc14f944505861a7416795ea85534c2468a405b905a05b41d989d713b601ec11f800b00b60aa45f8847306e255a444855ebabd65884a5591d0ac431ac4b10904cabd717942ff86ad0d5640ec8e7803504ea2014984882d26fe4aaaa55c5e5207a4b0401a88db100a4c2441694aa8fc71f8c08046278c4e57aab41c2170d7d59ee0fe8dacacef2cc417089d2ac6b58d4b0b566f84720e54829566b917a217ab2cc03b2d5e5962a88c1b12a2254b2b34d06f14b9082e1b18ad083bb2e142948ba283b7076c10581dcaccb1de43b8875cacb71bc4774543d874650f27d9c11526c9287e2f285e30efe01b41678fb3143e0a4ab2bccc7157659562928cb6aca709f4151564da5ce491c3559244819f02a40674ca5815a034a553caa7157632942958cc6ac9307141c5554b81d6552a408c6252b82204431d55d58f3208fcaea5641942a28c42428a08a9871de43b894c2866f189419b4aa7ac822adc2948aa6ac8314bc2968c9eab731aac9445509aa121ac4356915eaa13454c3559150a6db1aac8b1447b88f60e3413e936d2c820a8c04b8099053a279452e950916ba0f345ce958320dd542611e82db16560a2459d833b2b062e8c3cc95b92a1159069b6827d2c820d6c5d1809914ba186c1f5852d170959061a996409b8b00546e25641a6da09f423d838d16ba0ce41ad834906b22e8c59d8a5d0f3208fc1e18861107a55c413f829eac7f296cb1bc52314ad58d6297962b8a4e2e32b10c0ff13b6586e24389d8ac2f297c5cf85251721033e0f280ceabfb02a40f280d6abdb29242978b28abd3511404995e3949e0b7452455e1ab0e2d7aaefc2dd163d5756ab895b9ab7a0f0a8ccc7152331568e19e8a4aab2f52240498a5eab0f0b7459655838ee21dfc38e5573a702278aa68c7b707f94db613e80c8a32f09642f285e301b25342064d36d0192465a1bfc37f057d4db6355936caad7026c21e554b81560b42aa4c66516c154ce38c9488aa53293c17089b4aa3f124c5b6550984fe0a24ab954ff8a4e2e3aa7ac52f14b953764ee82e116a9535e1138106a9a3043c074869ea98b03f407f8fc6a987166c3ad54aba6fe4ab2a45c25726f552265af948185c2279aa3fd2470e264b12a2fc9e728930b7c5965445a88a0b7c16e89d6a88b2c7417089d0a87f07f406a541d96c2502617089e8a7a304b4266532f8ee21dfc38c447b88f64f4499753fd83060a2419a434f85120d3a9e0d3c113b14fa626785a6a7a31de43b8875d04fa4f449f493fd174950165d38a61280314bc5d053fd8e8a46629f4c27d01931ab48c840c58192000c0624b4f95a60e3c5a753d184fa45fa496c03712594f061708b50a76b12345bc5397936a4d0629789e2925b01ec9c9892ca65f11ec13e9196a633039c168506f8a5e2e8a7d2c52f13cd241e46b89070d6511ee23d906f1f49462e4f2916d85b62caa837c6ab0ee20f1c5ae87790efe1d7438d8ba5174641bc1e0874504fa45d2837c27d23061c4c8b64fa58ee211ec1e3877f04fa46048b983c10e421c5c5af447b88f64e5a6c8c0e70496043a23dc6ab04fa3e945b685e50ef21dc43ae861b174a4cbc3a28779232a111c230918b20de3644028937f08f64d027d2c7790ee21dfc3ae8fa5263111ee34e847b29e94e9605580d2a73b2dc45a0839116a14e5e13e919b06b64c149b6c6b123254d061c4954d0382035a997c7710efe4c668c18719260b1c445d149b1806e0174ae089b100f54bf602280d2a5f7092c0ff52eb808213d436293cca5cb1b6c1ad8ba2a5c3044417952d58d8a045417951b1a9160f928d7c305070d3e965d28b4b1f4a0e44a1e8b5c95bb0174433887110d24bd43e988ed15b93ece16782ba9f5327244ea839313d13e9656795831749214627088509f471834b154d038d92340a6e6c03b1b993e1e22395de90470f4c4114f6f8ef2552a7aac60b268117e637e85f89e67180c7994e278076389a748c03b1d2137963048de49e4318047904f3f89d2399a55cd41915713cf601f82749e6f00f4b5d4ee780723b9a795c03d2d2939463008e509a5b182c6964df18c0237c271cc3b51c713c3e07795869de30384a6b4eef836652aa761c6131d8538863d8937a82ff05fc710456d8b0615b21a7c177069d36060218d8086ef0e4c1bb4ee98476530a76dc25527093b663d285cc9dab0f3c98c4ed3879e4c12416c2631059247e12f891e91831e7c4604e378f4e4fa2045c5bb011510ae2158e369d87010c1f24d9f8c76188c31291b1235e10346cf91aa9d73122406f824320a651fc0804ea98c0a)) (q (ReplayFast.packedGroup 6 0x96c2e851cb80b61a443498b2112ae254c3508771163e12248e48353157a0f1c1e6838d07360e945948b1b2cb62cba8e4c3a329a5192604a8648a38f552ca58419f833e10628decb9f067e2ce28dbc77122db1dfc43ec3570e35016e43e805b0ee20d4c8b6519da84217128cbd3b513c945b61e3907b874a19f27f6c9e305be2ca27f2c7592a39360610a8558923b092c70c487d923a21f402d87710efe026452e8719174614bc2968b9d1b022e126cfc59b0a11360668a867c92db167c33e491d8ee21dfc38c891d291221f404c952900b625b43b8867d0a5a537468ac59b0b912fc60be84ca92db21f43b8877f123a25b46b18719013254a450fc52f291125b604c95290ee21dfc5ad852f2a65256e14483490539247604b887c91b305b419448c18f3e236446049058b22156a0a9c1532a59223ea2289e5111345b45ae487d80b61fce30a84188fbf293c52482dd14b91b1e1a9948a88f74c4c0c2405b88f609bc02d809705460d6c363847b04de016c04b82a3232e0d6452d83590d3e557452f46c788f609bc02d809705460d6c36346ef971215ec5b246c788f609bc02d8097232e1a7c359956d173d1ace295852f170d1a7e1f5861a8c9303a4a234627806a59c223ac2c3052511ae5ad837385ba2ca2195cb1d06822922171c4e904ef11344974195838a06f426540a3806a58e402f935c80b711ec13b805b13ca028c0ca82e305b62d741a983cd2a3e2e72171cb2b0d3a0b3eab48b78832b026452e80770ee2065434e8b2b05b603745ae8353079a0f1c9bd8b9d049a2b3c16780bf16d90b3e11e81010d02235c77483a5174906562f285e30d3e06542f285e30d3e0b0c5bc809914ba08f42ff82e305320b3c1448b3b0656422c9d391bc86570cfcac18ba285c701dc2ff868308d60b8c01d9349100a2034403930910de23b47408d9f0c761894338919c85c7037c08090730fbe1894446863b08ea23ac97a8626832b0b0c04c8a5d0bfe43149608e3d1012201c41488ed05ca18ec32083410c4a491c14c91b4814711ec13b805b13ca09bc15180a30d3a192459540a388f609dc02d89e516f255a43b885ff08f609dc02d826f05460a7c13f85e50bc61a7c1618289032a279419c8b79059e2cec19582e3014641da0cac339077e528c1b081948657037c16186830d6609d44028809100e4c2441488ed05ca53141b980f9209a0cac31d809d0bb20ab21b9c3b30b6e41ec867882d0c76190423985d90c421e644488893055620f43b58373064d192616d835316b911de16291b4864b060c19a42e3a69203e44028fed26123a0202dc77100b6528c13785e305c61a741b88089064a0a741e383cd26f60a4c10b8a1f0c921aac356846f0bfe430c8e79349100a4c244398e811ba20b7c95589b513c611dc2928e5313bd192634e86490d8e03f44ec849113c51b1e3b8877f258251fc390945e864b1dc4a51837108de17fc14c8361064a1ab435591b321864d2440287b710e621f46e8929f08ee4aaa330d5ed05be4e5a192c46f0bfe192401d8275100a1edc19286b101fa46dc4ec887d08b64a942069294864b11bc8da887d2542103423b83ff27324df4ab342e38bca17fc2f1869f05860c9417186ad0d5611ac16790c3269220149848e81239d11ae2ff90c300764d24402880d26124bd44378e810bfe46cc8e786270ce24a7c955840d123a0f9494342e38bca178c34f82c300b60efc13785ff06a60a741678649007609d44028809100e4c2441488ed05c603f4960964d23a2027415685d91bf90c961b8805b80b61dc43bf80992a520c941f594dd0e3214b4a444325a88a1a7416185ff064a00ec13a8805261211ac3558e8127821154233927f0ce24712235c5ff064a00ec13a880d10de511434e86ef0bca11ac68a93c107ce134c9be93232572152421c446b81fa586a192d4450d3a0b0c2f285ff0c921aac23590ad100a59b49848661089a0c9485d867120f1192686786b1218911ae13a9349008642b202dc26f0bca17fca2282c30d3a1bbc14f82cf2782121c02d86ab0cc211ac4029309064a473a235c275269200d47e243259d0220b4156956b2175016ea22869d0dde0b0c137829f059e4f0424382892cee09fc15183390b6e17fc341864908d61acc13a8805101a4c243e886c700b60c92363d04d20a24cbc38894888d6700d401d8fc688d70f7ca22869d0dde0b0c9e084870bfe1a0c06f932f29121e543768273100a4c2423591d90e224772235c3b30b6e20b42398891111e224c41e88890ed60c9c235837327bd1926a22869d0dde0b0c137829f059e4f0424382892cee09fc15183390b6e097c2f285ff0d06360413a8805101a4c243e8886f0c921acc8e3907b089e11941f391cb23ae10e42a484d323a91ace9b8805b80b60202324d4450d3a1a0c324832b01f241ea324c2e112b61bbc06f930907660ce42db9445058617fc416847311222234449883d120a0d6ca4487950dda1acc3b583270c6a192436388de8fc30b844ec46ef96a60b844ed437184de0aa61a982a2832b29744f28b3b17460b9411e957102da209c41f88070fe609d401a803f032909de154827686573fcc1678fe4864b0a7c16791d10d624762154c771287a035213bc47b05522fc45ae89e505b647244f28b2b0d3a2de406f85b704860ebc04c8a5d12da011403b80bb0bfe) (q (ReplayFast.packedGroup 6 0x5bc297846b0ee251bc1044dcb8ee21b1c1044d6f8c9a19e26b1c097054125be134826d066123a645e88e8926f0ddc1c981af2a1d1e5616e8abc8d3b2c8c16e8b54869f193433d420982de1dc4a22916d069e082234bc3ff28410d3e0b79399288908260b7945f0ee25114a51866082e31a646f1416f80b605bc0b88697265e1a4c10480d9173908263498ba312d625bc9ed877f0f2a2974a3f8523171d05c634e869302de2de42db805b12d625bc9ed87710efe279406f8697126e2974a51834f16ba2cec1d7824328fe2e3c0b8887d17460cf42918b9d04aa173c2e682090b1e2e945678b97072a414c0d88d6e926f1a4c3b8877f2a3e1a4c49b8b9d12d625bc9ed94ff0ee21dfc25b96830a2d24de99787958d2641ba34bc69302de2e1434b87950d2605bc3b8893728e62972525c2fd070d24de349816f112b14b45d14893959e0e545d246978d2605bc34b889310fa2972449c16f0d26535234bc69303bb07745ce416f82de1a5c3cac77f0d370d6cac7469782de1a5c06cc09701b11a5e0b7893729121a5ca94809906b23b6c0d3815d29ba147c44a4697926e52243ca805b0d361a5c449816f0d261dc43bf852d0a4e5374104867b27821dacb3b8685298605b4a0e8a4b13ae277c4e4823f09860e5417583c32b7a0ca2525c66505c208f45ab8ac1098602fc2c382fd29362cfa3b5c3490ed524de9cc816e88e71de4341820f035a06c42398a59083612fc2ae476b851224da261c7790efe12dc36a416fa65e130c0b78b5b1ac6025c073876b288e296a50fd4e907851dae3b581872c69257618791ae8ed7130c5cf877f00b61a6c34b955d02de2d6c6b1809701ce14b43b58b82925301340b244c3a65e130a43ec3652b05130e43e816f098624a4073895d14be565ca23496382ba069a0adc15b01ad2576073852314ae024ca23493785f20cc2494d4890a4622565ab82e113bd130e43e816f0d2e1a6c02d877f1252039c98c88950efe025c2618a5f0ed655a2494c6970d36016c3bf94892a52224c294947f29b9130e04b82510986528244ad56b0bfa05e41ee83d90a35224e49b82e112b225742fe487da65e21f2448c3dd07b2144a43ec18710fa58d2342c6852bed21f60b78a1f2632039c34b869b00b61dfc04b86b312c617f43b5c4b72989150613683dd0da617f21bac217290505be3b8877f10fa0dd434e834d0ee2528c2a08a5b16ee2ce45cf816f2ae61e5437683b30b6e1dc4a518a5b0d06037c11e8353078e0e8c1d2839b159a2e845a48727035e4f722a0c3750ee2528cb0b83750ee2528cb1b83750ee2528cb1a434d869a5454144892886eb46dc1ba877f0ee2528c02d954b14be2e7c35984b70a2e085cac043758d3a150438383748a8315045bb848f2ae5150624584972702276a1bac77f27fa1dc4a51869d2ada150452d8b77167246f4ab986ed02da0ecc2db87950ef21a0c06f823d1b96224444a8893107a1ffc3b58329035a0dd41758b4907360e1a2a0d56d00b6552c3bf93fd0d3a4e042d887950ee2528c341877f2ad212dc28b8167043e14bc5298a4b136a0ecc376824501be372c71d88951126157c3ff876b26e6150452c556d80b6552c3bf877129460fc4ab694212add57ae1a983a5078d55b61f8805b2a961dfca108771294655a6a4686b314a9552e3b894a30d2e1a6caae954b2ad155ae4a5894d0bf955a64b989770bf955764b389690bf9552eaa593db0a5e252aaa5c52f12994ff61a693fcaa670d2ca4f45f985f20cca261c7870efe4f3c42395a1098602a402685f8aa3f1c645d154df8a4a2e3aa62d4c50a2d53565c2852b1739531610b810e8a8b1ca40d9854492c70f741ec89690a2614944b1531984d609a498c54ab85d61b52a46c52d0a52296aa3fc4b7279d24de49b89350bf9508625b8512a7bf279c16d8b2c909f213c4f153b584aa17429d3c3592ca5016e02d835904fa4dc604c82a2a6471dc4a5152e5812a042a8ebc5750aee2dc25f8c51917e2144a8e4ceef1f4b537c7784925924a075a080c4851c75016e080805b0d7218545904eb9872a2b32590c0970831054e2978a5082032c8408089e91d72016a080cb2100b604044da89d71f4a1dc499789e706821e4c11f89d90d7219748e49551139217242c383950b1e0f0c0a989e0a39314b44ee4b2180b63e94080869311ae472c97282db23ae2c848e48eb98cea1ae2590c6910d262c841a086b90c2a14b45919551157a106405f839500ee3ae2972c10100b63e9434988d723ae472c3488b5304fa122435c86150a5a2d54aa880d5158202fc952d06b21520a9c8614fa5a54a278c95289b5265e3e92952c10100b61a4c42788d70a5e475a8eec13903b5475e02d869323ae0b6c9978b5ea3af4cbc59651d58b3252328e5cb5105b62c7a8e4cb2f05b62d8246bca4905b6293a427cb5b0d030b6c5944101a36e04044da89e706a60f349a0410180b61a4434985eb0bd217942f187710efe472c13e91c9236e0d4c1e383cd26f60a8c14e839b074a08cc10a8217043201b415d829306660bac08091d516ee12245b5410180ee037408086810fca29847748a388d030354348877f0d011f962978ba71dd22b42080cacd16d62e845a480bf06ee04043f2884e8d0301dc06e88d111ae22343408101012255e405c841b29aa2d8c05f8ac4a3ab12342498b6284b7) (ReplayFast.packedGroup 6 0x307e84580f920192fde10a86be97cf05841034bdf8cca56ca5edc2170b9d27e62cd875e93d727e44f54bd38912320a5e5c6b10d5a4b3a4fdcce713f6305a4e5c23f046a272a4fdc2db179527b64f689fa94df4914388924893db288416e89ec93f327e41708a6e977b54ac2e247e38fc61712591c12f099528062c8875a93f32ef45f349f7a9ce2c8a4fac9f3136e14bc51849eb93ea27ac4fb49b993f226e41a0833f13e927e650089c7067627e25dec2df17512eee3c88e3a975f1674a5d4a81842a173a537c2db175d27ae16e89ea94cb0b1457149ef950229bc4f74a3194ca28c2540cbbb05be0b6c60f4a6594ca0b845404bbb97760b845e94a31984228c2537c9fd05ba289a532cc2505b62f6a4f9ca6513e630ac16d8bde93e727cc9fb4a6597ee28d24dbca6f14ca26ec16e89b695030b7c5de4a6f9502271416d8a6e984327c416e89fe97ef27cc50046978efe1a5c0b84bd58a4a2f522fcc52f0bf128ce0c38a3297a3049c27f4b818d8a590a51dca3f067a28ea588c25901d204323cec79d0785177e2ef8b1096471e641e14ae595ca2fdc1c98c2896232c4466545df9622318c58885de955f049c0b24a83acae2a0c5578ab6950714bc2938cb094fb29f45418b2318422abe2918aae950729f45c09655150529f65e88b231842148c53e82dd14d12c8e297852716452f465c08a830a4a2f42972c6290815472e93486ab24cd46de22791389de33bc42ae51af8cca51828b6d16d0d621aac81e516da0761ab4826505381d211fa778c55b097a16b271cc03526bd38a601a935d04e105fe0bf95789b1b085ca6b4a8395062aea69bd3d505412a0e54182dd14e1308655b8a7f05ba29b2448c8912aed1f9610b87e497a32f5416e8c2096472c8c5e84cc78b0e15cc6284c1d8caa10f25c0ccc7184e0b745ee4b2399620b7460e415b8152029c118409382b6024a194c173065200b24bbc1df01ad25a6a23822726c1258e2918aa2929b0854a7b48bd87ba0f5c27f488daaa60a4a444c68d0cfd21f602680d70ff700940b246b38b221722341c353078d17e62938bd08a8756fc46844c381c6035a077c01d01de52c20eec693069d07562be81d480b736342074029a65e016c014816f813221f20adc25125ca0254a23822701c638a40ad81a282cf472c4ec405b80b600a43b8947280b700a40b7816703ba016c04986f080b707740b3802902de016c294884f0127024c972841929f61ae2194c1490341082625f86d4833f2c6416d89d280b705bc02d8b83035a0944049852316fe4b949c295a1033e0134a2941dda64600a20b3c20903b900a6194820914ba00a40b7816729e61e32194c16f065208245d18029098653cc37844c380520824194825b17450f2e1628b1e865300a40b3832907961dc468a805b0d1a414a1e5c20902de1dc4444946f13c90ebe5b98b65083a2e02194c77102de059c014946f0a5a06b65aa8b2305b627720b3d3990053082402d877f079600a452e894b129a297c52d941708d61acc10b8d3680530f2c104805b0efe00a45d1897312ee505c2359635111a12dc10b85168053258c104816f00b606b42978b9d16b62ca41948acd0d222ddc07085b712ce25a4a0b823f0f320ebc3bc87710d061dfc5b583a9005250a43af8b49172a157c0d98eef0e52230c42d88e70ffe1bb40b38b39069217e2194c69116ee038411f83410f320ebc3bc877108d6130c59c816d06521d7c1c6839f07862d2443181af1c710ca65b5869116ee16dc4b489670abe16545ca81b1083a1ff43fd88bd107a150c19484a105d63892261c96712d2505c17c84c32c552fbe2ca9372904b2fbc1cc46eba9f61062166c4851de106b64b1820902de016c341877f0a5e2e745ad896712d22e8434686910f320d0411f941716ee16dc0d6802916920e441e1885d2b7e1bb43758b39171a0d240c185f8835b16dc5ad823f06821e645d08b290ef21a0c566839507862184431885d107a20941668b3902da1bb41948e392b7e0bac0d681b116922e541c582bd016e157425d846a859b03843bc86830efe0d2417c85f90662059c10f827f1c720b340d782a507162d22829c67f0d7100a60dc839d0051372e0e082bc9a6f34dc359488dac6a12dc4464d37812e1f924b1d0530795223604b85170fcb089c08743cb82de0f2c37884730f1b235c4da46f1a7be2d7a239c52f109d0f2e104816f00b61dc42398ba312ea25c44f38a5f173e1a445bd848d06a64dec1e3824d071a2b441e583a5169a2e9c37887e488e708240b7805b0ee21a0c3bf8473173a278c594896712d2296c348823d076a505c5bb85b706a64dec1e38217049a2b341e583a516922e840d7878d0e4e17e459c816d0dda34da359c52314ae146e25b851688e71dc4a1e846b0a5e11ca1e5c771073600a410a83ca80531a343bc8387071209b417e82bd0052505a239c7970b6208240b7805b14ba26d4524894b129a28e4348824501ba505c529848d2c6e12dc23988d10b8a15f45284473876a1a0c3bf888d294e11cc1f887c502ce146a235c46b14be1acc5cf446ba91a55a45c1420982de372c3b8846b041251ccaf1446b9b9605bc23582092bc657a443ec35912c511ae0b78dcb08d60824af1887d02de372c34e85292bc141be10f931ea0a71dc43634209a65e08226f1c3ff0a2508260b78dcb2bc2)))) (q (q (ReplayFast.packedGroup 6 0x3bb62db85b30b6a16c46288c33188e172c1ff82170a29262ea3d8f1909f6262cac996210b6616c46288c531a331ebc2e4498b8cee51ec78c84fb1f16133c7d696210b6616d457688a509561b044c54aedac4216dc2d8889909321aa47d3498b9f16133c7d68f9b0b6616d42568d4302263a7418583011dda1d8c9958d188cef3e6cb10947b1e3201541eb85b30b6a18543289453099e13ec7c586771aee231c2558d430d823a7413685fd15da564c0b0898a95db16cc2da8439188e102438085129317133c2d98f8b1a863a742da84ab0d8212b4089830b06023bb499581d315d9231e2db85b30b6222944538899118e1264ae285888cef51ec78c80550c2a514c27d86512c420f5c2d880ad1a664dfc06b814f0116554433b898b2d2b53b40165621ad2a58847af5695a8f63c6422384452d3d5886b518d7728f63c6402a83d70b6a16c405696212d4a3e6c22e8fad1d2639a41ff840301ae053caa89694ad4b5a8c6bb947b1e32015471556a3a8f63c64230845f2d3f3eb4b5e8f9aac4351ec78c805507ae16d42d880ad2c4207e40ef8f9b08ba3eb430a8e931a661944734814f09f6022c2ac95510cee1ddca7685132d2b267c016566d913623bab10d47b1e32015406b547bad2a382ca3d8d232c4203fc761562d83ee51e2b10c45b08ae110c6bb8f9b2c5a3d7a761c5b70b623b0aa3dd6951c1616dc2d8947b1aee116c07e8ec39d86588424d547bad2a382c309966d08ae110c7cd8f5f03f251eab4dc49d2d33226c404562b8b6e16c4b1556958b6e16cc2da85b104ce014cb4d8d772d2a3e9c30296991a461ac424c889711321edc43988a310d20f940018005260e10a47a08f5f07b201bc056802d024e04947c58e9d0d9212cab4dc03d08b616dc2d880fd09362264434950d1f4d5a662db85b101fe5a6c6bb845b2d315a6e07f85b70b625a54b4cc49b113221a47548fa6ad2b014c22b84431f3638ac7af56938e2e1902b48c7a7078d5a363a286090cd1230612388c0ad0f1a4c0a24e55816e3952ad3d5a70b955a1612a85caacef0ea43b156718432120a96bd2d70525596e3808518acaf0f7425c942cacab1a4c9909635ac6a0b4aae7c6112b9d594e8ad913908964522b21c6cf0d961e22b1fce690ce258de07582d4ac6b03ac15f562b9d861264b10c89b10d51bde0a6815f28591bd637b86f50bf9586e37c8718ac2f1be4afbc3ff278e57b61138482abd71ebc35e55e987fe105a3adc7a10eb5578e1ff80f2abc302ec0ff40c58cda536c06255bf804e10faadec6912b471e8c35e55978df21462040c7b1278501fe040800100fd563e307891b0d8a5a2aabbc7ab0b9127b64fd89ecaae718b43c4556fab6e00b4a16806d05ad55b60bb81a0a64f4c9c09d556b93ba2d541708b8485df178c17755698cae10e2aaec5a10ec5552e3bc876d0d6d551e3b687770e3154ae12a951f8f561afa0a2c7a90d7904fe0a28005027d2b9610f822701712b7e56f8ae4aa2b13d46a24d3b8c2234ea7cfc6091f3d379601c8de4a7fb07e49fe4a458e6229124e5c23d1395146e37e851a920b1cbc482550f8f4e57aa3b5c6ff0ed5236619f88d8a8431bf4a1045cd84aa173279fc0371e7d53de3d5946ea3ab1cbc8ea43258e0a0c923e1c21b0f8533ee08b8cfa82d305b40b454e988c2111c84454afac2e58d4b1f537da95e515a85ed37d217a11642308447214d5376223922aa9af13a46a254d588ca115c845542b83f221f2650c4ed1b992aa65548ca094ab29545c1852516fd295e28e852b14ad4d9e5b18b6b09162db2940c65508712fce5a88bf3158542f685e844908b64a0285ed0af088642f28acd367285613ac2699158a98b087c2ac54c38b12231c43550b7889642daa58c5710afa325aa53c6c32249510e307804109ea510c373548d913223e433641ab84b206aaa44c4f71d55241e3cd89070b89520e2438c8495172a2c5ad410981ce0422552caa516b92d165aa8ac7071e2d12a3fc3691a0550d6a1a8e68a8ef18541a74851839a21424d8c2c51361444e885911b09ba444aa2fc11709be5042a1ec31f13020c5a9adc03526b601e2a14c03727995076a0e84f509be492aa0ed23509c248ba7fec6c30d8a3ff27ebd41d1fa63f5c26e8fdea83b507427a84df2089507681784e12051506636286e4a7fb013427c8aae9aeb00646ba52c98d861b92829c69526ea414a71cc05d1c714a3e964929909aa4a3a964c4d309d24b229fbc04109ea4f32591c6d316454f063068274a73709f430d46858d0a293a9b0c567187d4d7e133827b0059424634295a314bd35568488449247929161cf8388947728ec522415382a62dba5f9c38f16812a965528ace94770d0451d4a759aaa2fcc1a08a74a6bb0c3c150532384fa19ea924c6132cd929ce19e834114e50c9e3768326930304940b2494f930214bc4a74a8b95162b32649c18d22112aa6649852515512a961c78b4a95170e3c5a44963951650644b18aa49b97506c6e593f29de30e3c5264c0589d20a9a56fcc0507220e5456f4c05980a0e3c5894e3b825e141256dc727035e2496492874c948b2b6c19d8a4499cf0c0418e4c839dd24e6ca5e4c2baa6216a25f9cd5517e5301e0df8ef0962f551ca9c4ae1962e0e441ca8ae0962f2c5c1c78c069853113c91c4c21848a3082612c52313dd308605f857d28ed) (ReplayFast.packedGroup 6 0x12cc39e8ced1efd19267d084610e1117a604586191bfe18547d085e5001e17a432487099f4216cc2d886b90d5a314c62c85931c5919260e3845d088e3e3c7a9960d03f207f47bf8db51dc61d1469d45e98116014430c8dff0c2a3e842f585e90bca003c2db85b30b6a16c435c86ad0e12034407b849d112e2284451880f123e36d443b845d088e3e3c7a984fd2c1a4dfc7bf86490d8612cc089816490ef16dc2d886ad01ee1274450880f123e36d438485b51b82312c61b87430c9206041ff8f8f27fa1452384c5b70b6a02b40538f53088e312ca428c368117179400785b70b62022c3848ec71e923c4c23084471a9a3be4b068f0310ee22944518899121624bc356849c9f5b16dc2d886b11c7a03f4b4d4f498c2e376c78685ff1f5a16dc2d886b11e9212727d6c6171bb63c342ff84951f4f09cc7cdc80711da3e2e38886409d8f022c76386171bb617fc78685b70b621ac424c8f49ad3209ca78cc5b70b6a2d9ca758b629d8f1c24045800f0b6e16c47898f191e92225c763492f81ee1794b068f03125e03527a4c5e510e6228c2138ef92c1a21dc7814f19811635340458f13001e16c42db80fd0936225c43984271df2227445a87090bce3c34761c5b50b621c4429884cf09da13546cb8d3d1e051c2604587091e1937062db85b10d5a523424c4cdb809a58b2384c08b1e0e003c2ff85b50b621c442728531116a23c435886408117003c2ff8dc101161c2466d8da988ae360a6bec8a31a45336e2ff8f9519ab11646c147098bfe185c6d484571bf2010c2a8c5b50b6213a4388870907cd022e6e0800f0bfe022c252c45b1b05022e0458dc1001e17ac2f485e50bfe16bc2528ec309ba38fc691802f006e010445288a910ea21b44c583e108b2110c66a86171b763cec66d8d1d1eb207e478c855099ab17ac2f485e50b5e33546748d7d1bc2379c03781f90aa302b49bf802d02421542761c00f1b82022c25285e50bfe3b0c30b8df32c1a379c7a0c4431b053b0e0078dc10abe17946d48459088635da6d4c5ff1b0716d42d884e90e220f84384d6890a6112962ff85b70b6234bc30b8d7108b21aa424c889910d23d02045cdc1001e09bc30d8ec31f36110c2ff80431c7e1794045867d0d4212946c180d503f23e2c02184f50e11360e2ff80431c7e179c2f28d611aae397c2a480250996133c384c3e71b0636a2252c6a10bfe010c2db85b101ee127444c88690949022e7cd8443008616dc2d8808b01ee1ac424e964f1141022e2ff80431c7e179c0458d571e9203549bc85990b42132a045c5ff008638fc2f385e5011635842a48f5f1a5213d4384408bac1a4dd404580d49f371ac4b154ec388b603f47614f8b9b4258346d54ecd83f252726e0c00f0bfe370427484590b6e16c476683e09ebf13e49ff4f4189d20f82766c86911323b1e356849890cb16cc2d888649b8317fc76380431c7e37047664f198b6e16d402c806f07f23cea766d2491d8d370622b8dc09c7f137471f4ec79f42185c6ff4dc188b6110c6e04e3f87ce519c6914dc18bca35ac7c78f532c1a3dfa6bbcf951ae23d64b068f849a4716cc2da86c3095532ce3568b6c8aa301149ba8479015a154499d8230925f07e40fe8d971f3e3b3243bc6c30b6616d443b44db8b6616d436184db125e32cc255492f8b6616c43a184db0b112316056802c90ef135425544ad8b6616d426e86c3095a24ba432c7430b1112b6a3384aa801f21940078dc10b6616d443b8f190082116c22b8459088635dc7cd8fad1ebe1944b068f8b022e137c25688a910da0f9c3028fa690ef21dc691800f1b8223147c586778b6a16c40c684d70a6619dc658c8a3115d231643288c50bca18547d6846108ba111c6bb8f9b2c1a3d7a462c8771a463e9c1eb8865001e37042da85b10d6223146bb805128a6133c27b8f9b031a117422285331f5a3d7c45986511a664dfc056889b097a12d465848c590ca1184224845f1f5a3d7c7cd865109ee397c00b945290ef3e9c1eb8865001e37040258e3f28a610344628f411f16262c27b88771f36226c22f845d088a35dc7d68f5f015a1944699937f097a12d43588cb18b6e16d42d8849d01ee03447168cb1133e5a5271fcfa710ca003c6e085e50c2a3eb4230845d088e35dc7cd8f5f2c1a3e2c462c40d1e82135c4c5963d0ced21967d388c510ca348a715c8b510f123162db85b11c562314763800f1b82062c45087d31c1703fc03f4aed814e02b497b48c595da2312213c5b70b6619142134aed9f4e2bb469188a1101e51ec71f82952c72382aa3dc8a10fa6003c6e08aed1a4600cc02e8e329c5703fc24d4aed9f4e219646288970f6e219478c898b081a3d024c5c5b70b6a583a462c98b1f4d21960078dc10b6e16c44328869113212643588fa68b17073c2c546778b6616d408b84ac885310a443988c4801f3e9ca3d8f192c4219dc7af800f112e262e2db85b10d621262007c5b70b6616d443988a3084e10a42ee8645001e027c7d684b31aee3e2c27d94fa8cef51ec78c80550cee5af427e8fad1d562bb47058fa7100e38f47158d768cef5884a3d8f1900aa0f5c2d98f9b0cee3eb44c594530bce17ac7d386a92b8a30fc9ff84d11f1557167cd85b70b6257146208c3518b21344a7684331f165a16093802cab8b1724b428e2d0b961db45578d80931719dc7d686ad1315)) (q (ReplayFast.packedGroup 6 0x22c267849b28b213dc388892f115e22d445888a311e224346918dab0c7a176cb00449b801e133c24e808b081a126c02583d70b6e16cc388892f115e22c43db8989121a262c27d8d531b3a38bc73f826d025e1b4c2a888b3096a34cc61984451e3915460b8847d090602b429cc0f10059127626783d70116003c388892f115e228c69185390a0635844c48055113622e42a8840307fe100424e85fd0e664dcc2aa8123016a00b22a8c8b326fe15542ab8777043e145a29cc00f099e24bc45787b7131622c4486871107ae022c27d85511aca34a46a98e2f0a7234fc222826d0da6355c32885fd080a1004459455187ae014420b8551113612f425d84b51166100c0b88aed005922ce2db85b50b6231dcabb8c72913716dc2d98d331e9217243b887ab2b4e31fa2a8c5b70b6612741ff84b5132112762da85b1133e55dc4d240fb87b61294007855101f63aac267892f1166226c24e455187ae022c007804b28a610342678551118e126c27b87098e1226263db88a31316348c794449b89363cba463c08b0b6e16cc2da85b10abe117c28188c7131230cc6238c510d2e59c42e548c78b6e16d42d884bb096a261c6248c310b9605c4b3845518116012ca2984cf081a003ca2c84fb0d96117c77688b9118e348c794849b931638ac49740fb87b61294045800f0b6e16c42a894591d26133c27d86cb08be3bb445c88c71a46343407d892f093631b644d88b29173193c32885548d971b2c7bc487f9962348a2a8c3db094a105c007855110fe133c46d892f099e22bc45c88a3101e348c63684f72c7237e2636d6391be5236e2678d11125e13dc4578d7d1a1921fe1ed84a5082e154405d808b001e514c43f88db18da03ec6718ce9125e247c40788b898db16d42d88c6d07fe323c0d58a1a98db16dc2d88c69141a53dc4fec71118d9236e224801711b603ec4fe8e6909da36824fec5e9017616d42d883ff171a16cc2da81ab273227f451185b50b2616444e68a2b0ed2084410687670b6a1b6c514952b072a270409c892491b713b4671487f8176003c2db85b50b6221fc6248c31035603f4502487f8b6e16cc2d883ff186a30bc61985e90b2230ec36d84b3187117a62768dae8aa30f5c045800f0b6e16d42af845f0a72139461e95e9185d14e62db85b30b6a16c42818539130e31246188c470b92100425d951b0ca217f229cc5b70b660ffc25a8c32894b14e47ca83db001e16d42d8871109ca14c445787b713163cec252840d1a39129600785b50b6214e47ca84e50e2214c41ed88af1146348c7c2808b1172203c25284fb1b761f4c0c68e0a8a730f6c045800f0b6a16c4a2c8dbb0e2213b429888af1172228c40785e9094b514c755802f11b638121edc00f0c0621fc252887f07b6003c6b8855109ba348c45288b10a71154630185511e823d622a8c6031b52106c7c286031f2a35dc2a485f51ebe36ec02085508d97348c45288b1125d0f6e00786030116360c22d845708860f6c36584e90c0634e42a880430082379c1868da09a73180c74186c50e2224bc3718cd191622432365c6510cf637fc33f43db8b5e355c6688d650ca219ec33f87a30e7a1d643a78d471a720f6c36580290f111b2e36086cb1ac2137469186e51156244a69cc7a319a216bc2da85b10d1e1e2431687011a72120c058843f1cbe16442ca8d6109ba323a69cc5b70b6a16c421c859118e50f6e1ed94070bfa34e4013826704da397c6978d3f1ac2010ca3f4dffab7a4dfa6c1c00f0c06360a43fc08b1e2621fc6a68f1908923be4328867b19ff19fc450c7a3112f00a435e449d8b6e16c435880fd093921fe0458dff10fe19ec33f87a3112e4f0c2db85b30b624dfc8ea8c7a912f1a842db85b101aa03dc24e8897114221cc40794512a7e39343258ef928f201140278cff2c72376a325c5b70b660294325842e90ff16dc2d986430ca2194c77c8e4d014a10bc43f887513163b8c7794f498b6e16cc2da85b119520ffc63d4ee38b6e16c477183ff16ed3b8e2da85b1171937fe04585b70b6637fc32186510ca63be472680a5085e21fc44c8ee3049e167c9964ee38b6e16c406a80f7093a1a84763d4f10cf937fe33d867f0f5e37862cf946f01a933b630184ed007e24bcb1788b8993f1e942e448778b6e16c422384270932226443f45ff8f52586a259c7ab2c35022e00785ff0bca022c30c84b310ee33b430a86a90d723e9c35480510b6e16c43888dc119d2378424c849d08ba111c07b8df91bce02b49ba960d01a2165c6f9859309aa327a6f0c8970f6e262c2068de09b8316dc2d880ff093a34eeb36864099db21dc30a85ff0d621c4429c8641116a23c2629c01f02c914e638885b50b6224bc29c84e509aa13b40c38f951f0a4ff46dd492f8b6a16c499448778d62185430c85ff0b6e16c443b8499113e23cc7c5487790ee1184353c6a71a5d21de7028fad1ae11c262da85b1115e4ca2353c6a719ba00d47cd93c08d4f10346a986498c46262c38887b70d4d17a626784f71a463e12259c08b001e17a46b584b31f1e185430c8dff1f4211843a185b30b62515c40688cb09ca1622259c6150c3237fc3248fa128ae18646ff803b0c2a3e8423085ff0b6e16c4402880d10123e1c3db88a3113e23ec7a9849b01f6345c30a8fa10bfe16dc2d985b507d6103479a83f707f217642ed800d0cde) (q (ReplayFast.packedGroup 6 0x22c2da85b107ae26542ab853907fe100c4cf8c8f097a12ec1f6802d02e210cc07692f68a730f5c2da85b11336267c64784bd09760fb427b8171118e120c2198538933712fc25a899b0d31155e21b808b005e03ec4ca800f13ee0f5c2da85b1082e345c7bf867707fe100c2008db5133e323c39984fd00aa155c2ac8433037d27de2da85b1081a3cd47bf8d23114a21d445893630a6238d438a82991d792656007808b005e28424c9c4ed1b692626267892e8bd3133ca29805509ca17a42a484ed09aa36aa497c05528a510de2db85b1011600bc07d85b518e6264c4ca898913ee10dc4978c69001e284627284ed1f1e51646da492f896a0fb449784050e66345c7bf85550cee13f46da443793ee26242db85b1132a264c2da8c7301f600bc045843718d212d41f6892f080e10143998d171efe19dc6da94590ab202d40dfc1bf005910de4fb89890b6e16c44ca89930b6a31cc07d802f0116003c20b84d5080e10147bf84c1097e15242fe8437005a015427285e893ef262420c49a789d2139426a8f070a923c0a4d2c7a11a3526262db85b101f600bc0458989186a3c3444e845908b63e847078d6a931316dc2d88995132616d4639840d0096514c497c4b52842558428a87770e02087c0c085fd086e157234cc17108fa120c21882272cb617f225bc22108f2157207dc5b70b6616d42d884b701f632a463d8f490b8f145428982270efe120a07dc69901f616d42d985c7195d03ee34c9399096e003c3b485b70b6608343b3892f0a2e4f3c28982170b96547c35f855f0f5e03ec2ce8989181e2bec54c8c7f190231f46198341072a19944c8d4b50785262649784b71bc503ee1ff80fa925f12dc3b786bf042e145412a85c90abe523ca3786f90d324e641ff85b70b6608441068767181e2bec5088c33153231fc6408341072a236ead794e707851a6eadf85fc8d3312dc00787c30f4a1afc10b82550d3224bc28b86f907fe16dc2d989888d3316cc2da8b8a896f16cc2da88db096e1a6465787c30b3e1e9464684c7160e51bca398019004a049c5118aab01a2311c09c80bf1a511a662da84b70b66236c2e3c6990f5e32ac9cc8c1b0b8e172c12c82e11445171e2da85b30f5e32ac2db8c710b8e311c24a953d14451a669cc85b50b66306c3b487670b9251bca47855f14462c1c1ca86990fee248c3a682e10cba1ae465546998b6616d410895af188d12de46d800f134a0ffc28784b70d321a6c07d46998b6616dc007808b11b61a644d283ff13224e64607850f07ba16bc3d2938328de1afc508821b18661e2424a8c7d0d260b6c5e247c38f4a345225bc5b7001e236c4d283ff0b6630cc2db800f0116236c34c89a507fe16cc9cc8c0f134e09645088219096e264428783dd092a31f43d7941705b61f0ca358bc4934f16dc1ff85b32732303c2e88c7d05c2284416e80d91789269649789a50b9613dc20749a5aaa24e642db85b30422083410b821904b2095428c95970ede1dfc2e48d150906157c6408c33181e31fc54c8afb14220e541a089f72b5d24be2db85b3125e085c10c82550a32565c3bf84831313319c63f852d153124bea8f86bf0ede1dc43d285192bda03ea34cc5ef0d321afc3b7892f098a10145f8492f8d321afc3b885cb09ee24bc202840e925f17bc2f685b70b6616d463884cd0802009421f847c8d3316dc2d985b5042e0864a068c7108021a6424140fb8b6e16cc07d8c66920b13a478648db8b6216cc4d385b718f616d465483dd01163d2446d8c970d2e11f4241822701d202c49e38a2d087e1dbc62884950ca21ad465e48db8b6216cc2db8c7b1e9216d4654800f18a2236c65e8495145a03a4241877f20a6146404b8d8c91b7133c7a485b70b6616c463d85b519521a449eb847d2c2e089c058843f197e4f1c32b86510db61dbc66094130eba0ea42d248c788fa11fc3bc950a8aaf15542ab87792a2d22ce0e294a48e1316dc2da870890ef1e9443b489d9ea6110c786489b94361254648487f989a313c36d8c3c81f716dc2d980fa90ef164454089048e671ccc39b85fc8ff71a4497b470998ca31dc36d8c788d97183c71f46a794561b6c5144649816a10fa24ec01b0056059224dc0170ff50fbe3d186ba87b730ec36d8c3881f731fc36d8c80805f003c01780fb0d52180c04583db10ee126c353849d0c923bcc78e84f707de012c20b46a78d5216dc2d8845d0932227446484e510c9127630186491e5d126e1ed800f005e03ec36586a7093a126a353c4e50e110f6e007802f01f61aa42db85b50b620f6c36586a70936117438884e5093231b429846cb8b6a16c4781871109aa21fc29846a787b612722a8c051015a034224ec08b001e1274252c4ed09aa51646d5449d801e1c4401786a90c0624bc45a88b111e2243431b85db0dc5126e7bc84d50d950f6e007802f0d52180c2db85b10e220f6c69d849887b700bc3548877001e1c4407d860308ba11841ed8ef91e0e35342a4960d0bea3b0c7af88b51162365c478890d09da33b431b8e2f1bb6176c73c8f33060a3a921edc02f08c21174354800f0c060f6c6b284f71d561a9a1edc02f08ba003c38886a90c06022c0289453081a370446d40fb8c063352017c00f0c06022c1ed84a501f6126ca298eab29f63a4c017804b1a5e34a466e871109da06343dd807d001a575a24dc00f0c06) (ReplayFast.packedGroup 6 0x58046ca42f1804609fc178828106f70c4414e42f1924239dc78580230eea0eec3c183bd061e3a8c38d8f1706461c4c5d8425f864639da121c3bf2121084e11f824313850726323866e80f72bac622857f1881019e31283230c7a23ac97a8111050e0034178406380ce344c2538f6900c637ec3c2822f0ee616e410e85bf0d7a1ac414b829b012e0b5c9bd91971461019e0318dfb058200cc2ff80770aae129c45f8f690f0a08bc3b9821d0b7616fc35e810f0d6203fc50a8945128e01ec51787c90fa61ed447a84251e421a9c7a74063894e181c03186b11ed101962488b7680c7018c78488bf0c7623ac47a87b7101e09d4b1c8001007e344c6d8840d2b763cc47bd850d07f9018e2df80630b7601949c78f4e80cb3da430986d680c71a646898d670d663c242068f3100c63d3cb138f9728ae201c47684a71ca23da2031c0630c0e129a031cd67013e1a6468986b31e12103479883d10076097c13a880d000e155c3e0806700ca018c7ce40658ec2129a031c5e9007609d44058903101a1fbc40288a32612027c1e8825f19b216e42d785bf0aae1f0474895d702861b94ae7806700ca018c76f823503921ff4109884b107e14bcab88d271d1e0ddcb4b93c91ef6398c257837b07ea2fea359cd670076184c13a880d10de1b6c79b86b31e9d1b6e2748f9c8d673b54353d6271f2d1a666b3803b01f21acc7a7809f0d4e1a6406146a78bfe1a9a359c5bb0b7e5ab46568e632cb21834b118f968d4f1f543e5807a8d3311247b445ff8b7a16fc02e805f143917ce30889512591155e08b81150aad17a636286c30aaf3a3cb4b8f7a8aa7045c27086c30961137e26f910709ba43fa26fc4f509be483a29cc6152c0912fe3d886b6837706ec1278593040512ee10b937a896f1be428944a5a82e1af2240c2572a7510de3d286b2837f070c0df4431808a2312204c17907bb09240d143db84ae0f121a3c2590b95084623e84b725ed08361a393bc81f7071439d838681171be49e3402f881e572420b400f801e022c07d83dd005e10dc35f8219041a084429c9484842308341ee84370d7e086c10c821701f617242c7946f005e022c2d78409042226144c183da881324fc49e83db88120f6c3bf8171097e145a1edc7330f124bdc37e84310bf9084610683dd086e1afc10c80fb0b92163c2c8855f291e00bc9cc84950902129410883db194d12961ed8c1689032c0c1edc3ff27ad08463b482110ece0e54ad787f712461d3432e93252bc627ea106c3dd01f610dc2e4858f0b22157ca47946f27321da42db82110ece08346058c6f15ee28346178395092a56bc63587f712461d3432e86b8841b0f7421b86bf04aa085c07d85c90b22157ca47946f005e4e6400785b70902394cacb84bb07b60834645852d154108362db8211041a1d9c36d8c1115fa2a7c5f683950676236a240c4a5001e022c07d83dd086e172424086bf0436085c10a8591005e16dc2d783d90aae50342f487330aba12fc28785528bd3265c36d89988aaf17fc0174553a82e1e22252c3dd086e03ec2e4859128de00bc00785b72c3612ec1ed84950aad12062a484a5134d10de07d83dd005e1dbc24084370f5e4e642db8553181631ac6178495141a036416e8bc28aa716dc00783dd0f561e9421b83db0f5e154c2abcc890db6321a2a9c43707ba1e943d59399001e16dc24a84bb01b2154c60982dd1791154e2db86db18220b745e344bb94321b6c50b44818b1e54c410b85ca886f00bc208c7710ede57da204c5ef0be6102434c402f87ba03ec045800f0b6e16d4208802f0ee21eac3d787a518ee32ec65b8c4d092a199451482590902172c2a496050b1e1f747c2402f87ba4e6407d800f0ed216dc108820d0ece16d42e4946f291e1afc2af85910b1e09540178c650e12303463c8a0f15f230c454b8495072a04e463a89250cba5392017c3dd01f617242c7946f0b6a00bc50d8c3d092a4f0c648402f87ba1afc10c80fb0b9251bc9cc802f0116003c2da8437134e1d9497b869113dd10dea2c899288230f7407d808b001e16dc2da843709761b6c20885c90d7e164410c8c790a724bda208c00f09761b6c21b83dd01f6022c2db85b50f5e1e9463c8c4f0822120429cc5e9134d12ee1ee80fb0b6e16d425d8c650b1e17242e587af04b231d45078495186112ee21b83dd01f6022c2da84bb0b1e1f0c45e85c91c5a172ca8d87af042a086412c84312c0a4dcc2418539130e524229cc5b50a7212544d094908a7316d45158a27139a19942c38f94897703ec1ee8437005e022c2da8c3d09761ebc3d28c91192a12543328a1b090258147d044bb8b6a4e6460a8211041a1d9c2e4946f291e1afc2af859114362bfc12a8c95017e2a8c1ca8341143d10de38383dd01f6003c2da87710b9251bc2c8858f10fe1c24348889b08231c1c36d86a7092a32e21eec02f001e14e44828539086e03ec04585b50b620f7420883d907fe100c200899f191e1ccc27f8505096e157c2ca8597026632d458484bb0866058caaf44bb8b6a16c44cf820d11664bdc5ff877f02e252ac49b44118a72103a1eec539086e03ec04585af0b6a16c41ee85570822266c4cf8c8f097a12ec0b8847d090610cc2a98549043208b4a7c85088aaf0f7429c843701f600bc04585b50b620ffc200899f191e12ec2fe8431113a312229cc43701f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf642074c498d2657aa623c24d2af530f61d29690874f09341d393f098770a946414c33872656ca101c21f042e080a617c69108f930ae12683a3040530a61c887271b1130863aa874f0f11306e61585ac982f590c2654c15a72a16a2345c57f04765182080c6730cea27da070c0e10d160402609c6932b4530469cb89e6981f4f6c2fe865305a93036b05867c98171d3c284464d8c9a194ca3e4c038a5e2b42167c2cf13c92ffe0fc8e2c97e3549460e8bf082a7054c5b549b793de27cc29389b697fb08643b882d497f7113491c4bf18ce20b4a5f6c4eb1a8910d6076843497bf2f7c35895b897bf4a1c3569294979359a45ce4bc5843206925e1cb5f29022e8a5d8c71f08d52e2e5c5911d09d244b25c5c4eb09da496a584d5250ce12c1e014947c96074b6c8e54aa181ce2a8257fc4b90a092bf691784d524692bee89d84e522692be627584e922c52bde22d803d07c92ade4c794cf1c790ab616286471c36002c1564aab8a7a350a551c2df13b12a8601482d6951f11645474a998d5646d2547c44724fd2a062a485a894971ea499786bc945f16b42d485490a0928b660385a88577194c15d4a2b8c1e33f2514c2f7266d287e02083e4943b0e8c9f14a1b899e11aa50cc65313ed285636282f2942314bc5b549fb8c0a18948d849f799fe1ae24e6c6db2acd269e3d788969343390406b499fa2e21c448ba499b8f4a37824ccd08f0e22424a4cbc76f0efe1af24cac4d719f5264e1b48c03055d261e9f6898e930b0b141b48b1a857752fc15d80af05ad10d621a92f693074a1c4bdc717245925e622d924892a31a4497247218f561be439049478f421d744a2c7771b2524fe07382d6924703a43fd49198df2145a470c6531b8d21e63d1935880cf1b140334827923204fa40dc6251bf9204e02e9624827b04f4233846123dd197e40d882705cd18e635586250c02248c162881b102623b441382830c720cf47ab454f9caa51a421d43fd8a9e55a2008c50d0c460f4438884d50d86251c008800d07fa21e43db8875120623ac470865f0db904f6230846908aa04f49038601240a43f48fe945909fa179c30c920922ce1c44a2b880b100e240c47686410cca4c0426a8d3d240504f6230813d240d0a161628284827b18042348461027a25144a884cf007247e42069209127e3fea4a8d20309ee48124a2c13d099e11844bc84f7128a481c9018117128f1b0c31186090a1a1c4425788a5114623b44858e64928b1184904493f8e22063444e413d88aa11a4755893f128a0064089802528a6179409e818d128e32849008e5f2429251e8b48e5f22c904f6755893f08c2459c9019207031a135c09e4945928e24fc7558461128a459c901818d022e37324a2c979128a118422a895092f311842349204928f2514230845508d2135c4a3920512a324f48fe494788c2480a4a2c46108aa11a42fa85e728a6005c4a284d7240a47f472f9202928b1184903893f031a3aac2309167027b180401c9639101a189c3f787d1017e01f4006813c927f118449f8ffb1d5611842069167240e47e430686232412515c388880b100e240c4768e5d0dcd24fe2769208927b1524265493785120b5a492c35f2b3520663378819279107660d7839303b115ce2b9951092470b14740490589de3caa46dc4fd0935231e2de94d8918b00a4a5b468387361a0a45ec6cd060122ce30b82a2913b1b0c08b95e686fb0df4180489b8496080a43fc0472d09212e32284470cdd21064208ab7151e121c54d4841ad425a7241fc693296d1ff63d883c68fbb1cd452547d5892630823e4c78f17bd1f063d8948a8f730d5c38f47b58df61c823b4d41d22251d363a690d321621164863476792f625e401647618c0e09ca3a6c74d08b6119c962474da532118494547098ca210fa23dc47b04611b6e36d90872116110c84446db8db648b4224922a8db7116c61446d796460c5a342c2430d091ace5a895df16d91a9e30586050c1e4b3a34cd565174517fe37d83328bd30bdc19745578ef20e1a212d4e303fd0fd604c81a6850b1ee414240c381f2030a12fc039039a031a0cfc60d1cfa515a062c25f1e2203141fa8bfd033d0fd61dc93e52bf63bdc22a8d4a818b0314751825f0f0e067c2ab86d107e9067e12f80c51d4610940cf8023045a0eec1de8b1906460cec73b8a49124202eca50455784be03147518425033e08b41dd8bfd05ba57ec59d94a1067629720cfc787077a0edca22819f0da2462a212c02307720eec1de83b7163a2cc45fe832305760ae473b85f51da1067e1dd83bd27be0cf40cf43f587760edc140cb3316a20cf45b740c58772097c788828127ca57ec6a58ef708aa0fd421280c51d960b741de82bb0c860c3c7d18dd8884b097c78884250d563c2a212c3b704be1e1c3ba86b716b9031616e82db16820e3c1c880c487eb097c78882812bf6352c1dc93e51dee11541de8b1e8503097c7258bfd07ea3b2c18883f51d963c441878dd927520a021fac3bd07722c6c1db8b1d0efa1dd41c683910eba2cba12fc3b90436088c1de83b704be0e34afa8e4b17fa3e0c58e8b1b1d460da41c78e77157a0c1caf0892085e3189431d425f9d9657d45fe802307760ef41788b1907ea0c3c751830904bd0fd676595f517fa392c4208f0b004609fc6ec829d1c7a20144058f172612240c15685dd0622) (ReplayFast.packedGroup 6 0x17d42f3867a883f15b44a4844508963c042b6894908a61114253841f001235747928051081a14fa400c5bd0b762f645358527179d14fe2538d0b045e087408793a51cb60b14ae08815103a20b2210c97d102d107e2b68949088a0f4c25388bf0ee61e042dd85bf1eee1c6430187110a7e3d94add969709523a1c13286c51c5e242c46f841f084231fa29fc5bd0b7614fc400497d8fa2303a2b6d6270ad9252651e9681160217d44a48f4708be356458b840d1e3e16e42de87810cfa25f46c98095295d2c5eb408d071e8e16f42df841728622c5c160829e962f08ac2dc821d0b7e04cc0c681a310812c06b40894914ef185433d4a5780ba017c0044a3d9df6115c7a3497d8b7a16ec5129379099a14347a5495b802a3ab24acc6c30d8a252e78296971cf525264a4845d08a23d1a4a4cf5b088a3dca2b6c5bb0b7e4e3c2b68d7308be3dca2b6c45d08d235722b4c5b90b7615b45808af10ad22c2a2b6c5b90b7615b468e8c409283326c587493b8b2251c249cca77147a0e4451f476b92b60a243b5827b04fa05ec6d48de0926b170458b49338af62302495c52518310f8e020844b07c51d9e36286090e8a191c372890b261204444c941c583162272030c61300861374030408189f63a4a010c943126a0b7c16d896b12b2020401040278f5656a2010c92b126a07140158021004e006c499848919f61d9a499c93512860b6c4be492b926a07141a98961079a12344b346bb83924be4afc41c5926a250c16f896b038a24d44a1826704d20b6c4b38959194256d44a541c592d607143d7826d128624d401482db0d763f944ac41c594ae096c499826d07560714495493384b632a2495c943127224cc49d894912823e944954a5794ae32a449a4a57874609b252aca5514ae296c2908b8c829f12f40a785009553258c55c8aa89c4b376410042bd816e196c15e40f181e200b24a2c9451211381625a95310b2a41ba461c1b1072a51946ff88c3031e507a6ffc1b128ca59acb374dfd88b249226fdc6111e66572c1394737a6fe1794a2a938f0e6e02b40288e9701a64e342cb889b09f638c26fcc6150ca219fcade867a9be7000400681408cbf197c7404ded8e5e1d720b9c7730ee209fc011823125b205dc0b98e41052525de05489769bcf1e3c332952c9bc713e49fa46418b1e173c10b95308c7f1ac407f807f0fa623d42e9c6410ba618fa607c0331c6518a6314957287af0f5c6074de187ae549a43fc3d710fd10c61eb84308d370f5c34d473387ae1cca0dfc3d7037d10961eb8424894b0f5c2524ddb87ae55ba0b5c3d702d537661eb94e28deb0f5c37a46f787ae1bda6e0c3d726bd1a5e1eb869682ff0f5c0bf432987ae0ca20b8c3d702e136ee1eb8e249b6b0f5cac64db187ae55e20a3c3d7028d36be1eb95349b570f5c9b44da987ae4f6a6d2c3d729f136861eb945c9b3b0f5ca1b4d9787ae505a6cac3d7272136261eb93769b070f5c9cf4d7d87ae4e0a6bbc3d725d905ce1eb817283030f5c0c0408387ae020a016c3d7005917f61eb85fc8a9f19c42a792812c6d35c636295ce9ad71ea49924d678df25822656c4e5195924ae2b7892a86fb1a4c49b412b82560df2482c60f120917a63038f3c8427091c109417b82f617a221ac695086935960078da49ac3003c77f4d09801e34226adc00f1ed9355e0078f669aa7003c7424d51801e3aba6a6c00f1cb1352e0078dec9a8f003c6ad4d3f801e3dc269ec00f1e8934ee0078f629a73003c7ba4d2f801e3c8a694c3d70586250ca1640138b66004a56dc39315b5349e11d919c82d309940b44a3b877e28ea411c263104534762c194b09a2f0cecaea4d1589d6209a689c0e925ed3446a5d846a9a1b1be46c94cfb85b6250a654c94305b625624a5cca9129509b6136826704d20a7c4a1809705b624d2136c26d12b125fe0078ed692e717442d446c98d923544681426d86a625fc13693bd12e6252c297896699db0d846364ca98a5e25ca4d5c25327e109b6136826706aa0c5a4bfc26d04ce0d5c18b47bd8ee21ef24aac1792b2d253e168877104324dea4a1c95512864c6449a494392aa250c4bf89ab2c220d641ad894e935756dc135826905a20864aab497f92aa0b84676896a928732a44aa8ced135609a413593192b6e0b444a1877104320b84ac0897e99db09a413593a299d313342814ca992aa56dc134826b05a20864ad548d98e5e1d7a426c8d9109a0dda25dc331065e1dbc25d41c5838a32a2671c2591db1337662d8c39091654e266cc6c52c3a1b8a66ac387070619644d14cbb86a6287265cc1f9015a527265bc5d919dd18f631286070c7932d624b849113b132c6068949d008a5682657cffd200a1b248224cad89d2135494644d189ca138c26892909957426c93281cf224532a6136826b0e760e2a3f1c23b0afa124c05f87e2994f104499249bf892a121c4df4ca186c20a7264ac15502ba1692421c843100d32463bc875e991b1ddc3af4c4f890a313a2e6c7a50b99322e451890b259132263d89414873b0e74a914c818726508a1e4c383070a08543b683c895fb2bf427484d3249531f628a876f2d0531ee12a94ee9257107449541d7847206c40eb4c798df60cc263bc36905e64bcc9e44c7183720e0a637c0350c1a39f413a4c6d8f5a0f1a633c7770eb9313e2b191c887b307ec28243d787ae)) (q (ReplayFast.packedGroup 6 0x47243dc2ed1202149c299800910f514ce004841f00c6513c27e8f8d1c1a14342994901866a002420f80630b7216f44808aad031a370c2b3c4fd0acd24067c083350b7216f42df852f152e559c471c4851eed21ee70685699e36370c282861328225a5c2b445679c1a351478d433584560874b1942ed820e107c03185b90b76159c64a81070ace0c1c1888133066a3e04004841f00c616e42de8ab9155213f40b0887b0842373c6ee8dd7023e00dc79f93cd0c1e219c43681111146240c17995d305da149c2918a4290f700d441bc4a7117e1c44b1d45678ace0cd47c08009045616e42de821d03462ae441b80350c2209d440589030dc61c4425348379afe00cc0c68a950fde244cb0084a68d8320dc6e74567883e018c2de85b91f0208ac10e944f03462aa427b80090ace1b0441bcd7f1bba063451546c19f02159c20f8063289e16f42dc822b043a068c55484f715721b043e9c18d0fa51b062dc8f810b7a08ac10e81a315721b043e9cd451b311b0630885b90b7a2ae408a95d68acf107c03185bd0b7208ac10e944f03462aa427b8ab92d2e12840048dcf1a8a252a19acf810012107c031822b0b7216f410e85bb0bae1b042b686c50d86159c0d187d315722aa40c68335106e133427b81132822256241bc5670fa6063401a8c011d12129a3e9c5bd0b76249a2b3c41f00c6513c1838e8a8843107c0318df5289e35fa1d6c41f00c626741d68f1b1b86134ca278f8c875b267420f806309d213546cc944f1e09041e10e822b020e04cc0d08cf90012374c2b38035075a3a9c21087cf0fda158475a811709ae05022b0c41f00c61dcc2dc85bd0f0213dc2b04421806a047443d8836875b184ca2f8eb52d2e3b245158e72820f041c6c74335806a2402083c22b0ee616e42de821d0f0206a42b0841f00c6513c75a80091ba616e42dd84fd1d923a9c36180610e7a05842d440098582041c00483351d6a108467c84cf0066159c08b81410fd21f2c43d8c0f00ba20da19ac10708420024764841f00c6513cb4b84f71b1e39cc75385671455002608384a71f220b043c081070ee61c6c3e99603094e22fc13e8421099e3494301833500120f444968cf704ca1b1479988e312161a8435588df075a347a496c4a71a4a180c45f8421099e0bac4d486c31e662006981890c866b1e0408387730e3620043e9822b04fe0cd43424801820e25223e9c107045608740d44285845616e42de821d0509131e6928d0f09ba3402215c1550b491086083822b0ee616e42de821d0f021c74142c1a9155108be2dd85bf0326204caca87cf0fa61fb44388cc507ce182c6de8da72c46110c6d1410785820a542158107094e181402083df117e08bc3c282d7062620042108a5715ba13d4263940b125a4fe4b31933f0bea268c7b082851cdd108669284f50842349430289a90d8a33f464c93f690030b0414a842b020e129c302804107be22fc18984cf15ba349428284a10e224bac4d444218d86045c3028bb8820f28f43c287730d7a041a112c7dd0bf9041e2108aeb045e1e1414a82d70ef60874112830f060a0d4c1c3888f057202ac0834421845e1e1414a82d70856129c3b982c50842200435b8d1f0d562caa400c22f0f0a0a5416b84a7062608ac3b985b90b7a08743c085bb0b7e588c68381a30e323494ab38711100210745e34421852a10ac16284a70582295c21095c095d733cc16084a70f0a1dec3b9830f1cde392457586b70eba57c47354aeb94ae00cc02b9439099e06343888bbe947b129c45f829508560b0418987850ef608942dd85bf15d6340452b830f060a39ec1c38115147a588c77d82850576393a142c3d304c202941424a3d9d9e3c6c25387850ef61dcc35b8f15147a1d74af745f1883e018c3bd87730b72087411285bb0be12c3e3618366944b34049e68d24935316f42dd8cf72c96343a299cf1b1a4a3b9401a85332af916be04c8aa88a6f025c04c85b90b7e2104a9b8527144914ce9c9811c87f3119c924411d806a017403e411b99a61b0c20f85af13522c0402f8537095e0fe429980790e1e046c08e80df091a0914a2d85c495bb2b7476949c7804a0afa496c0f900ba18144d8892d089e34d24e0c9c31382148c4e34b019bea14344d44aef8e7a1b72575caeb008200dc6724aeb9b3200cc6804a959bea335c6bf4a8d8c1e0c8c66c4a6b808238024bec50d12fa58f4ae94a41917e395a364c3690d91209e0208826947b1aac78a497d8a1a4d8a4a0c03b2b9d205630894188adb1b0c3628df52d2e373a2b5c025099915a608a8e9e8acf06340c78cf8898f16f42dd8113022e131c7c645618e3a2aa220fd6810ada15840e3856902ba107c2dc8b6b0ac2071c20f85bb1282159c40a45618ada25f451e8161083e16e42dd856118a231742b58c40947b25f42af8ebe8ac328f42bb856118ad28f66228565187d25f62b6841f0ad225f40ae8a4092fb107c2dc8af10a4a2c3a4a4c773043a4dea2b6c41f0abe0874112856d04022b0c2dd841f1292159c5b44949883e16e45b5456d883e16e45b5855f0ada59fc20f96790ee61e042918525129215946318d1b152925263b987810b76315468d8a8c902f159c2bf8c56902b1494546456d8abe1dec3b9867d0ebe0ea429f855f0b7a16ec6ba84cd0a0615a620f85bb0ad215b42bc93608adb2bbc2b08aea8a7f) (q (ReplayFast.packedGroup 6 0x1e063c090a09257063c7e849279926401a48dc6310829245e13f8023043a35dc1d649018f421d72326c6170c99238e1598224917f013caba422584da09f4112401f803e376a45ec0510d2639040698d9101ad1f3e3e787ed027d21ee2e08530906f061410e41979e7e1c440cb886884631bd4118464d8c9a19ea40cc05101a5204e14f88018f12105a3e9c60523611e261a486308f0b01743128e128f031c4c852477b9ede0e223b9c7a92b061af2391c15b01a51c664eb89d3067a279a366c1bf0ab1155639985548d831d243a392c48d6b22d42984695816a02c41d3462b8c8e2062314c15d063118761e08be88be31ccc2ad45bf838216f60de802c833724340cbc8ed0ba5051e02681970336056c0a380d103be01aa2ddc5cb0b92085cad645b986760d045f545a7a45a063c898456d866a554a2b4c27d0cfd159e10c94ac8ac30eec0bb821c8a6f05240ac8d2886970d2ca63453385620704a6082d48a0f18541eb41478042056c026814701a106960bc81a480e301cc038821c89af08849c692e30d2a120a263c4f92cb912a630192f080cf180c0334065890e0192253c60f2899122e27a891b277e399a23dc35b0e3d05fe1a4817e885710ac0c9818d21a910ae7f0818f1f95108e3068272800f001c3144421800e305a20fc00718410fce003847a87c3001c45e415b800e056a1d6c00725ad0e9e0039334866b001c70f42ed800e1b32160c0071b5504b6003812c850b001c6d2406b800e01aa131c00725a10986003862a8463001c6c1422f800e4c4a115c0070f110876003823083530d7c1d34063800e590c9e84013815a37e473440098c06200437140078012001c00480130352018c6a08d2a80c7133c004841f00c616e42dd8ccd095106a625381a90026087430284a6843b004c2538009058208741f0886d1206108470686c32c3101862ee86e48013004c020800900c2129c302950d15ee0f9c221966309ea36dc7b0421d8012004c22184590b7616fc70396231bd1018643488ed0012004c25388bf0c0a366a004c4a7002618140048061035237bc16082ed031e0a6c75841a9854e004a08dc3951181018600983df0759004e004841f00c61dcc2de87810b7616fc009840d00960184b11943909ee129c38c811b1eee3c947a38f650e2214346e4411daa9e30e4505848d18b5046e3b9878100121c643c286bd0a6d01860098009081a1dcc2de8781094e1c640308f771e4a3dcc08d8f6500231c44301850d0022313208dc013083e018c2dc85bb289e13dc5ba85a30b4a0ea42f840618ee61e0438c87850d6a129c2dc85bf00c21aa47d7871119ba24d4a414061802600243b987810e321e1435a84a7081a16e42de85bf150654e43888f431f5e35247b08db7267e59d42868f8c80270eb478d8959002601840c384a70c061c443718cd10a75018600987730b7216f43c085bf00c231cc54d85270e323212030cf0100260eb478d895900121dcc2dc85bb00c21c8c77a826127c2187448b84a70c061c444d686e3197e242c48688df11da108c5208efb0d52589c78a4061802611c477d96ad2c4e36dc7278f151a9e11842de85b91e3625641d682630c12191c70883d10dc6242c48988df116e0fcc29840138ee61e0438c83ad1e3625642de85bf094e180c38886e3121a23b4520801300c224ac54f406189163c02009cf1b0c061c444ac83ad0dc624344768a410d4200242dc85bf012a551478040098012004c08e8d00802700240308339045608740d4841f00c61dcc2dc85bd0f020f7c692871d0e2a2aa408d944f002504760048061067208ac10e81a90ee616e42de87811a4a1c7419a8aa8823700246928d0f098e1b0c28340098f02018419c87730e3a08ac10e81a90236002420f80630b7216f42df822f099e064cab38d45050a3c6c27e811d155a238c54b42858236566452b84a6845f1e0403083390ee61c74142411b8012046c6bf8ceb00c20ce4115821d0352107c03187730b7216f43c0871d1c1a2aa455c856d0e2a13f4a148ddc823700246758133023608bcb4b86c11c1908be0048ceb00c2064c08d899d1bba00cc0998df5152a045ca2f822f0fce175c5808b0c82370024675803300c2064c19c822b043a06a42b08df509ae33143f387e90f6e228c3e588b11026046c70642eda8be3d94b4b8f7714563a1a083c80711da3482030c10705da3494215800919d608ac2dc85bd043a018467281a309da00fc4b185330d8a1b0c4d445338012573c6754061801233ac308842b083e018ca278d0f0d86135403086e3122a203c283800919d6107c0318b752d7a337ca2b8d1e8a0f00246758d0100862892030c41f00c6513c68786c3001233ac3bd87730b7216f42dd8963062205542d3873d0eba0184b5e8d008857002467584cf1a4a0cd46a28d008027002467584cf066a3404021957d10da240c433811110e2333c6728505094226a43628a2b144a004c2834335801233ac20f806309fa339401f883685db3e0419a84cf05d90cd620f8063045616e42de821d0b762aa421581a285db0bb4004841f00c614cc2b38f81066a16f42b48ab1031a370a2b4c009023a38343e98568823b107c03184f71f1a38346e181170a1a00d40c6811c8a670bb4004841f00c62404293853310f613dc7c68e0d1b86045c2868035023b050477287e90f96) (ReplayFast.packedGroup 6 0x1722695c02915d5349610b81fe8a0f3454283464d812619320e2c4e103891dae1a4876a87af34541eb442584da1092690c093069d122e020848a902f15f440b4d1f8ade379a1f1c4f107c5053e2cb814e9a3b56dc6f04d1b89ea563a463cd151b111cd639a88c68a6703ac299434b82ee0d2a49dc7a51275345698c80209a1f152427b85e5087e00942f384ca9a0302440448097004200b267ec6750ce6024c01085fc84c309fc130489d89c222724b7c96f1b61294e5298b5e992b52bca10846a97f7325422c8bfa992b48f4221924695f7138c64a47038e062bea66fc7b127f532562748c94978b14dc5e2412b863604ac18f4c418aba156c27b85ac888b08cc95490c1089e4a12119c44504652ed65da8668983745bc6a2922c955b157427b85f094e7310c539845f210d29d653a8aac982b380ca6d9346981309b46da4a73988648c24c8c2fb0705231e17e83848f8308e438d465f858a197a38dc793132112860c0851685f3337c60a850885ef0bdc7de844d1f8d0bde233844f206901ee2e0955b00f50a3e096842080f701ec2bb857915e908ce67e927d0e35024e04988a10465095e33a87a31b3a35f446342338466039c98c86b9135e04642838b20848f296c5cf834116b508ce68786b90cba265c620827f004609a452582570f82025c148828f0fca0a8c0858a730c2e013c17b82f905ea30240bf80cd1b2e056caf58233048e12822b9d0390316453a123c10b01761f9452582570f8234042358c1b2a6215cc59b82cd2072064c1234d0f98821ae413f8023012e1f94085894d023215b41494c4184ae358a600c9af094929ee3d1827f004609a453d4b49980208aa45ecb491a2d095e12b8299021622f412b880185322002526d1d51729095e1ac82569247472459f48c3974e0e445a645df949a293a12bc8a1012e509c19c810b129a1f9435c8f6f2a7e3104119825704b2092c60b8389053e013c1ad9479124612822b9cb5b17422b346838b950f3215ca250c99714b2340423595310a2e12842ef852f16b62dac5d08acd172a161c4614c41812e042c54f87e5129a043c0ad80e5053e31041828dc1062604c4085894d009e035c44d9489083129665278a5b149a2962123c247149d341e6838b5a977b0c6c1cf8300969f2d3c5b040cd819603340164b878dde2e0a5bdcb87149d298e596852f149129665308d0f11810b36166852f1a1d294e5688395174d1e7e1c78a62859b2dec2428b6e848f292452d8a5114a629643cf8247059a158c5de4d0f94a212145294a6194c215ec5284a4d94c20e445264d079d722e825a4c39116912e460a6815f00591e663cc8793174d2e1e530839514712dfe5bf8b87173e147c5c64b879a0e14745c84b7f970e2dfc5c1415982b205240164d0b802a102a669cdd919a5177e5af8ba715a22e642ef8dfe84c3008c1304d078a522dfe2918b7e9a0353cca5746efa3ae1bba292ca5116ce14945b54cfda50a49f48554cfb8a364b925bac405080e2dd267cc21f017235da67bcdd907e519260df864899e7110c85d4ceb88924982222c45f088a115c8534ce5845e059266fc5090a0a07a42a685a8906f01ac41b4cdd87560bd4a994cd9803a102a5eed30b2b8d05f60be8bdc8c671c0431943d98b520f642d14c43a9aa490c22d908c95132a24621438b87560bd41c54cd7888e42ea669c5bf0755071601981c499a3101c0164c5b87560c0c62d4ccf831a4e82666c6c523293316a748d54997f37b42d64ca986120c3c1994a479272291a53dc29114f53026a9e8923049651e253dc6730cea35f4613432984ce0d6413d832894e734dc15145b9aca216e45398a7a8b7316e460449cf847a273a62acc5526f5328637f949e978b089c5e2437f81660dfa60bcc170755326e05982be97bb12e428a41a38fca068a536ca6d0bf22f7264ccdb5288d3256381915c92ef01344bb4c938e0a05fa63fc15100591c6e22190b88c5f18bc38d86fb052505ae065816a98e7165498f4c5b8e76592262bc353111d31563d3867c830b07c40c24c4d82b6035a57bc01d15ed3116a19829298834d7414f4c3f843214dc98747518ce61e8c33a8751184f1bfc115401f803a007a610c0411a2930661178284982f0c0c1c54c0f8c9e1cd42fe401f802a007a600c8c70e0217f25f2c28d0bf918ce2028632955b2f945568c2697d709044dd48bd917a10625f4c0f900fd0826399820897c7013c9d24bd9825a4fba5dfc3150a1116e62dc8bbe979f46dc8a44bc7a0ba4194226905e977f0cfc5f14bb983fa4c72519c0f32d551c0e27584ed09ce4a4a37fc7030dfe17f24e0ca3313812dd63998b69837e156a58bca03162d06169bc80d3030a056a32bc65704552c5e2499640961b0aec1694b018ca617f257bc02503092bae3a8875704552ae61a782d695630c341c34aad867e29fa495c19312552a7e10d822d021d289651287170e2a49da54dc24903fd2a5e01e87d2952b391c4d88ee094af5a2c0a14a438cfe1cac2fe46f58f521bd438d4a41878a0f1c51ec219299928ae0a68db4944b48a4388922680cf1c4c03349ad8536106239ccebb25f508961c48739044925664ac909a93531cc448042b98156335415c499da8364c5c2b44963ab061b424acc0fd01f240624a5c26d0442086437b81fe9293185cad249359d561062496c0ff20ed)))) (q (q (ReplayFast.packedGroup 6 0x14fc010831d1aba0e8465a87ed1786223c2838221295e11ac5228a17099e0fb4b2b83011516044c29785f31de2293a605c9ab135a26ac1a4853f0cfa0c7420c8089012237bc2358c0b1b0636526f7cc57135537b614c841887434de406a83a1060137a601482d3111d357618e83a106022b949bc94530b42081a65accb51ab9339e4f18b9d05c22d6a4d5ce95004219f418f86171afa0c6413d89ab0f4a27e42c893bd28a6331e59191592ad526ae33e950f13552ae60c781931fa926ae18f86171d6626ac22289b393722f0a4d5d469111d231e463888e91b30d7c4d54241848226ca197c289065e089c55c45918f4a164446c4b0996120af265accc7196a124c4f24cc793c612545ce4c8785120c9263ecd291b520b5253ac08f010e00b2537ca45060126e653785b98e2a1c5c9614389981e0e2219fca750b7226e419f849318fa15f48604bdb8ede2f6a63ec9b9017e0cfa224d14b0892419a534ccc714d131d6202851295cb006402a8ce6937f12845728516937b26fc4de4a27836e02e250bd2670e2249aa0b8c0f102e24bda428c8510a4e283e50784950912321a507ca35090e285a428c851092a122463a4851944e121c50745bb90a213dc2dd485198fa144a3e7c18d0f9d1fb63f68039007e41aa3f6d0d9007641822f9c5f302861fb4405827110a2465430191908be7455486c85f322992146428827320d600e486c485184e245e483590d9231a21448ca4cab8f4a35f44fc4c25984a32aa6f3d2a9231e473495f8ae3229d330e8d0850d234528f60e98cc28b97172451e85ca9bc303c42414cc184662a22541c49b155e12822fcc5f913820b7c5414c6ba32a35149454bd5ac2609ca538c02126a610c227fc649263d133627f8bd109990bfe46382ff1bbd29b60268a2186b20592506c21b0b9d1ef65068a21091231aa168c2d10f7a0b4a534cc5d0ae233022fcca6d0bf229a453845f994da17e45ea4c2583a2074c8304bd197a21422518ca31184a27ca4f6ca3113e614a44f647cf8f9e01f26efcd2905a133de0af8cf689a7134c5a44b17a18203e481c4a698a4614bc53449ef93e627bc28f89ec86eb0dd435f4a038e221b7a222ca03162e11126eec289053d375e110821903fd374e13f80229b9f34a416a4a13816239a2222c4451426121cb2040f181da03c26e4d2851a8a463a67cc48301da1c22648c771192132363b78c8c83df50d4b1141e383de078c10e418181720602656d27f089242b2367ccad0d9d18ce92a8d4522f1134e3bc863289a313442694cad89c6139492d4b7d8ede2df20cad61f16460652269ccad2526134c96346cfa4e613a492b4195870a0e0c367819485b309b439a83831b520b62629c01518a52df63bb877f16912d0e5be8b5307222d0a4e3c1e90b5919ae67c866a87c319641c089c707c1370e399855c9b83278c05f8acc9b7b1c5438b90d09b6f35f43ae495992b203f407f8fb89b632c7419e8b1899b3201c3038dde97e329445b2852d16dd2f8621a8cd895cf2544af5418581a600740c24ad9936a2f844eb4a3b816e2fc219fca3b15b228fc19f8ae69b571a445764cf9a67a0f92677c331065e1bfc113865119f132de1138cf897f7275c4f3834113692d8e56080bf13ad12365b58b63091a27625dec3e5196e1f4a4e1c237138526ce122823b13652a4e3058cef27612a2654495590a5614a45494afb977a0c7a570c15b01a12a1618b8e23063d29e63498d1c948f2fec91994dd245924e656f89390a5e2b8249cc939148e2a141c78a7895c32b8457d4da7a4761c4491f4da588aa48e2548d00d031a4442421c345108609d2543ca91137b26f42478a869b3b024c7634d8b8f4a19f2675c1a71d261062666c21928c5307e9e98c1e999729ac88584ed2469328e04980d498ff0e6c3fe4c438dfe0cc25bac39b27025762535c4e909d6446a16cc22105b11ad643687110d6924a65ba93fe8dcf328c2968cca8dc308bc49445d78dce175c37046d994d621c400686d89873058c63f42cd859a278c2448b76985b05c46894bf98f62362a539ca73188648b25e9c17108f916f61c28387056216f257dcda517f20e4c6164a0995f61c0a3e0c3950f81111624a8bd2846708cc2228d9d141128362438495141930de6669166982f334c60b4c3199d6428234dd05b0892448232bcc391862149c54344018cae1a6c2008c3699e7116c6794b5597122d541ca8ac69b4b2b845734da383a6073489a4d9d88ca42da692c21f1a4907a60fa81e90439366e0df855c9aff35fcab34d998082512a6c7c48516f1312e288840e979f024c33e46338c6635f23dac7ab0f692f1e5e38bcf08aa119c8974c378cae10e249ece5f0bea24f2503ca911896149c62f46578caa195a501ca03140d1b762b286dc941342a4229927a9407280c504848d186d18f631e8d898c0e385a227d287089e4aaa6c1c1251c7530d661a82bc9aff270424a8a8297cf16745f34c278776309a62cd265218207348a74bf197e23562227c44f218511de23b91d0986b03cc3384a07940e30d42478c589ae7133c7554d6394ba2e3c2908b849abb2db465a8b6a9ab3395407d965e82fb52bc0be846a9aab088416a4d4f987a19f26a4c171090535066d482d69a6f2e74a6f8a5c9a6b185402594530f8619f2505cd350cf928164de8a0b0a4e281269ac7a50eb2) (ReplayFast.packedGroup 6 0x2e8a1b9cb5b06e62e72445c2592931221e2358d0d14a9204e33d865118591fe65688a390f2b14bc56642b9970a121c5b940cd819a0ae440940cd85720a7c1458d91021634546ba80cd00a237b2375c4f728a515c601282fb297d03360668029134111de4498b5c8573024c1338295021602ec02782b90cba185c1a9830f060a348449f894d19aa11dc2b894790832344c1ef867d1d2a1f0c48b846d8126019423645718126226c2d0867c88ef042c37582b888db024c2c08abd066a11b4443888b11761fe457f8d7916360b745a543358afa15c215cc10b009e0a54133830f06b60d4c182894d0fca2e545f58a990572226c19a84f70262033215cc029099e253466a82b90fca3a5c6898093189a09640328b170f2a2a944b486ab08ee2c7254cc94d0fca02540498a9911360cd42ce80cd026212e453e4a99899e253466a82b900521f940498c4d01ae2af412c80ad15da01948188b170f2a2a945ef820f15311e56581879497d73aac4d64b95852a039c49f91c70ef22572288c511082916062c08ac0970f1aac3c24b7bac2a2d8255ec093005224fc35947df812a024c3ef496985ba2af41c78b1a850f18941434795812a024c5e44251997e16920d1c1fb1812078a04ac09512d2068c136810b0f2a01340a48c988347094418881a28f2b09440d146818f4a1d7217bc2f70d0116063ca8ace8af316042bc857715a51a7634e8b8496b3488c91484dd243901d61348075005916065d0858515990e261368388816b02d421e43ad84fe008cab69403075901ee5c3807b0b022daa5a9c26d1afa2422353c6a716a64a5c304929496a7180430192988e6b4c5c39a4b378c1219bc99e9332964f013c06b45918b22569258bd2c3239e4b04903876724cd13362d484cc8f7f183c3df4ae18c0e180c300919a8ae32e542b88b6a8d93191c36447358e6a17f253fc46915e929be33e853f1d6629ba4ffc1cf0b1901969b380651b1e2e72109c21315c108f61098a7f047a27fa4e1c23513852a6654c91b294ff084c5708a7e96270b3435c4aff967e2d4c7778b5892471bc40b38ae70a5e2ca416d892295cf2d6416d8b26918f118c22691448d0340b481284551f750b3620c8029059a024414c8353111e231c16b8d1d04420bec6064633804a12e425042cd883200a4af5814501320b34235444f8d02278a166c41900521af457384112bd6051404c8153059a106401495eb028a02640a984cf0d7a1e8ca5b8ae70536024414c8c6b089e0c440a881610c6629e45bd8d070a5e1bc2227c0290d7a104420787750a12141457f8511096a29e458996230de21c442274ae786b62b9c5058b1695cf10642078b37011202645738aa8966f0d6c59b87c3162d2cde20c8089166e103c33e8bd38f522b6a59bc41901122c5c2078ae70cf92c5e20c8099295d2c4e06a81f30e45282e505805a926f00a449b888e96172bc44f34b01a90e4ffa115c029111e0ef41154af1a8922e8a572c3ff17a529865308a5a95c309145f5456b8ad610fa56fc9d513a2276c4f089e3189e2762377cdc116c624cc4f445818dde16045d04adb92a21af2556c75900b528fe2668aa8937f385451f444f955a113a40bc77f05a91f8e2c38ada841f18144df41d5902e2cdc5788b130ade2c2a0cec7e3041e07520ccc19d009a06640aa8ae0927324e44ac424384862c5a56ec4c11a012b2e56f84931f512ab66798cac951702c46a44a718302145203ec7d1001a01f2513cdd7144d29a602a943c8adb15b44ad49bf806e26fa522cdc514e1205e40b8a6893f31e944fc4a3d9a2a35023b5cd150ed51c063808c7484d709ac580496b8042024c4b5417384d205ca48bc7331559238e1348916844b238c11249bf8c4a2b724d5c09319911f4e01b87d28b7b0bf42de48b98a5e28e237fcb6128122e922f9cc0f2a99141e1e38bfd078913fe59789e905be2e920c0c21f044e0602199c6ff06650cfe55e82df159d0cbe6128c58848703fc07e8fc280b7016c1ac816f013233aa02dc67d2a1e141c121830d0626291402d8e9301aa4c8c328846b17e20cbc34286da80b7141c1218a4501aa185c18693230ca20c4c13d8e950a7e19f40108cab02a205c402d8e95004219f4655853f0ca2141c0a88171088a0354759945909f6323445c8333067e26aa02dc05b0d0a1b6c0a9405ba66e016a121c67d04861f0c2f9956a84872a2c06a85070cfa00841218c8d09fe185402a8e9309f619ec7598651137e52ba4d5d221211648e49218a3d248113fe1218a8b01aa141c01089ab18a6126c660867d0ca21c2420c804710fe13fa4d5c67d0486323454584cf01aa32d46e48633254a52bc0a98e051355090e23585072d7a2a2c267816302a213e406a8cb5254a52bc0a98b632656090c60d8029111e37b468e4a8b8a0e29160b0867d0b3e11aa197c61727760cbc4474333996e0cca3f0cb510fc22db24d5cdc103a6158c56545718ae22b3249ac0bf13b9231e0148b0d111d17ce5e185f30a5a293c1708a5c8be7279c29689b48b23194c6e594b88a0f26ac74a867d0042141c2c88617053632ac49a45918cfa141c3d289ab06923a5429f80210b2218547598cab28a62b945fb8a448b230c7433e85070b2226ac1a98d9f198d141e4d583530a7e302c30a8eb30a0e0a5446345079816185475989ab06a60d2474a867d0e7a)) (q (ReplayFast.packedGroup 6 0x11cc18a91ed01a60354b3e8be3015a2fe4b3b921518e24804228939c815f11cc0579083009e062418c81910ffa024c6529201059247dc0d191ed1d3625dc9bc80d52cfa4e941c18161242a4e743d18c9128ea10844c6920e85931a8ca7d4191815e420c239819106ba0b1e6a7888e8347112cb3e9214832311cc0c480af2106477c0c8829706ba0f6c80281930fbd064630b8d2108e606248cf893f0b2246ec8f691df07b63daa0c4c0af210611cc8ef88cf0312401414b835d233e54fc8dd82c50322063c5244191831202648024189919e02bc841861708e6477c133818b032247dca7d801302de062433e853f07521d5c06a8c2d28de21049044189815e420c0c891f729f605bc467847323be062c0c49215012626ac06a8baf14c10646467847323be062c05790830312485402781a30cfa024c65281908347233c23991df031602bc8418189242a013c1d494790323480422584f100661b641f14189a87e1d645e740af83120d2c057847323be06448f683c1034603e4802829703ba223c636805a8347275c1e48c3d143a3ea20c8c34b0052062405791bb08e6477c18a88cf0322401407c8abf0ace0b5444789d1074a094c16282ef075a467a0c8c65d08e60a5c90c919f03ba0b144478b2b13a20e6c1d283a3079a1ac419f8b1b09fe1a2c5944189869602bc30b847323be3484a3e8189062a233c04b80bb200a3aec0c5934f0fbe485461581cf01150626057834b0c2e3484a3e91bb017611cc8ef8e9b1d3a3a648f6831907b60f043ef8b5d163a0b1416382c9233e0a5c90c90051d763634357818903220e0c0d18b3f01160db41b7839303a64f745b092150dd2107a1a5c0af0176185c239826715460d2c024829719dd0d2e0148ac11546024c057861708e6477c1338e9b200a03e44eb83c123da0c544678751157e32841a594030c9e0e2a560caa3012611cc8ef8cdf0ffa12ec4678297157e4012551c8c515452afe07c95fe95472a8c239871e9547024c05791bb08e6477c38c80f9200a0a5c8cf82c503ba16f66d886f0815f194c2b48aa3012616f405780b3004a11cc8ef827b2c1652e41be8a79187a1c7c14b871901f24012551c653264516f63299323297e4f9c23991df04f6194c30b82670126077414b828d05120a2c80285fd181e1bd407c85bd07361c623c2c88d27cd11ce3c287d7200a3a6c42b8359052a0d4c1ad81dd00524824378888f0d7a03fc3d7847313692a6616291ba9527152472a4a67831a30823c2d2190536401418991070066486c30086ab241203fc3c28295233d1f4e35586010fa6176433547d7812e0b34025840d243248248fd862305320a6c8cf916b156e1f5c84188eb194a1edca80920094af36243ebc98f2411031e04e881d0fae23ec9ec80c70726072242bc29b01ad1a2e39383930d15207eaee8369103e215c1cc4a39808200f483349c981e252124d2cd771509267eb3283ee92ab224449ac63319a123863b78c66918f116454947c9963e2a8c5b6437f9b8e0dfa3cad653118e44d4228912e8dc343ec22690f886ff0dfc10046d181262c1c3594587926a2d921c0ca85062e0bec1c08d948af3267c38b91988ae3035c6e9829e8a3b1dd43be875e8823161c2be8ba086eb0f54587436186ea104217fc09316250b6601486d1111d077630b82d903ba2c3216cc2ff00924d7417f80490542185c182888d05b10bfe30b82ff0ca60d84349867a86c3185c17f86531a3a06f42b8960b0ad10d7630b8d15009e0d841ae88e10ca602ac398839f0a3a2a84069451d85160a342de85fc86c3013c30b83611c8219f404980d286c31a4c6b7435d809e185c583937903ba373a105c1f90dc1022e3ca8a3906c22b1c0458acd06ba082c56087951472025417089c886c31e540b78a3884171e5451c820b15861e5451c836129662b321aed3b5159d022e2e087c90f2a28e404a89c9048a1704294851d15a22b2437c895502f2022c1f88ac501be2694569857917761a1c567835d2c1126963ca8a390df226923cac79508f62b4252ac27f127d1bee37d95068f2b1fe43ca48b98d8a045452b441187fe10449c584828ff300a4af59399159e2b042c082e101b227221bac3ff0ee20dd23e4cacd14aa2b0a1b0c7c9012a0d8471b8ad28f932b3cada88b886c315ec3c88a55139209142e288d312221f242e0892514720d843d68c0286c324941e383610ff11f261c687c907362afa52ac49109262b3c04989c88f2f1e5c3c88ba6855f191c1574a2b807a33d4a6549a197560cec53349698c222f524aec61104e6202c48186e32b8e1b0c90149238d3a1f7c09c858090670314b1880a08ccf46f452d45e18c1220c4419811111f617844858667112718d436f4817a656145c40b86308c83163c25a86410b9e1ddc6c0488d8c2e3acc14a86532642595411080f59ede2572034c06901e915be66c82708ac72b7c57381671686248c2b1856f17412006b5e861516a51d6e0fd95470eb508163cb889281af035c08541a3849608140a6815f0345035e066896904da035c1258a2a81af0334026834901ae00a418980931d2a0a7c4d0888c81af03344bb8313060e25a4136804d012a1f9414f8a2b0ada092c43e80d71aea02ac1c1869f1002105ca3e8c7d2a4233ea515c04d0fca043c5158c4c92d30c4406648bb84da1e946db48938f36) (q (ReplayFast.packedGroup 6 0x4ff427c809513d902860fb84f104521e0c1de83b70142088c28b8277077729f404a8a3084ef0c4cae8422389e20ef41db93fd012a223a050c1f703f202ec28c89210142049c27c8a6d062d028628c80c5017602846af880d10de184c02181f703f224843be877504460eec26c80691dd6340c1b48e6d1e5a59847d5875d1eba15749f4827689b313746a243bb8a32031405d80a11f1213a41538f7c83ef02ec28c85670142248406284f100460eec1de83b7009a15b40fb8571062215cc26784ef09b201a47628f8906462abc04a89ea8ae702ec28c8567014235140624571abf6008c28c80c51abe20149848e61058a20b466d8f4c8adb15c428c84f11dba02ec4908e8d1f321dd43be875f2bf619f47308f930e8a15b22b8c4f1077a0edc1b98519018a15cc1db83bd09e202ec2b380a10eea1df43af85710afa15d45e6816115ae2ba416e8b148ae7146406280bb0ace138c41945718aee15ecb18456789e20ef41db8567111d15b601183b9077a15c22b3c5672bf602ec28c892100461df41dc8775077a0c4c18a875f0ada3b147508e451ce21d1c2b8c2c506d22eda2b6d5fb00460eec1db8571064615b41628e6d1c8e1d1c30e45719cea3e0c721456d812a0eec1de83b717662ea45d6857b1341159eafd8e6106260c5475b8f831db9151e3ba8a0c8a33570c278877504360ef41db8519012e026435f89f48a33151c1ac856704361dd435f95c30a8e008c13f82290f062aa418995430a31159e0b08a9f01a9151eae8877504361afc2a38567013208a43c18aa9081a14622b3c54709e208a43ba821b0f0613ec27e85170b9e02641de8551812e17e22a3d4e1004513c63c387750d79139e3038986836706cc2a344df8b3e293226bc4f10082050c9df83e8894f371c64d81fe836b092404a8021153606d453a93ca891b01446524485891a129c4f1848513b5129e244849316ed11cea54846f866a025c237831506220a8a237c335075235d4049853f012e11bc1dd84730ae22bea239c3350752024c1dd95531d2a0ef4149809726b911be19a8b21075235d400380930a7e0fb4afe838b28ea34ac67480970a06143c20b446d81ae0a8a227d22124ce1c4c9354335812e0f8c04b82a30f86001c04b894d06ba185c150827b0fca2a7c9db8c8d04da024c74a853f0ada19ec6be844f05264f54328855b12de0c3406586b30fbe160403283350ae6490a227c0931025001e227871f000e09fc011874f0eaa09842cd8097012a00a415194af083e19343828c45052618c427b80730a29113e00383fb84fe008c1e4c09701ad0e260c6889c800f001c04b8416800f1d3c3aa80290b421d641e480070b2a166c32e809716420f7c30a9555129a042c55080bb1a6654fc689838908d90f9604b83e3953e035a1e4c097153d0e2e3288a76870700ec31e436f998a491c6d2908a86db058418d434b8d86327219fccf92c450ca6174875f0cfd0ba63278a4285cf13d425341a383261c5c31f418989ce074409f40a38c224eb2034c0af22d6028c8cf9209243218940349005006a2ad2034c0a3015e01a490d87d7053901a6057916b034600ec841803f220e010c8fb800103120084051919f2432189430392091d361aa431d88eb0f6e4bd498682c3081a47eca8083fb240211bc056855100d2135c0f58c188347028c8cf92190c4a02bc52b916a8313025c07b80a3233e4864057916b0c0e38e480240a3814603dc057916b2432181c0c4921b034647dc0218d5f101a21bc90480fd21060a9c1f28457088648549008cb90ca2583426f41a38312486c05180f72432482407e80ff21064014a7d87d723be1c7c014881901aa1c5c576955102390626057916b2432181c0c491fb24124fb470e41898312028c90480ff081a40120c4c0af22d647dc6fe9208814702bc8b59219031240141519639014620248fd882924121ac40c8c2e705861e220c4c1892432025c14c920923be1c7c35887171469062604992190312401414c871f23be1c5c4f3418981261a84057916b243258e44068809100e1f4441488ed00fe0b9c17485d3058614bc01495eb089d041e30381072c71031e1f280c710d5033e305866a815f033c05786b8819f033c84180af243611cc8ef92190d5606244f280f9200a0a5c0c891ed07822d749de8c6d1482566c5ce94f515e10646067908308e6477c057921b24321aac0c489e501f2401414b919f0c7203f401488cf0322068c44782ef978a0b5a0d1c3a307360e941e6808b16962e946418b9c8323477c0c78a5c831302bc90d86ab0c0200a40679083027a11cc8ef80f7012a29740c488cf0072062c8028297233e24fc32f91bb057a305490041898322477a067c0af243611cc8ef80cf012602540c48297243240143558a5d0316233c0c8d1ed07b60f045ae41898312233c8cf80cf08e6477c014893f031e02543ef8a4916ea2a620c4c0cf012a11cc8ef91ed07b60f04527809703264012067c04f015e486c23991df1d36062406a8191220e0c6406783a303e2223c0d1829700e2486480280290d56062c720832914b9068e0c480d508e6064418c83a3111e2f8c01482d2832303540c480af24360c540fc91ed242a1d8c3a486ff08e628720c4c47303120c6402780af243650fc06980d517c6485405680a707464804228946b02cd062602780af2436) (ReplayFast.packedGroup 6 0x40ec019834b24ce0c3c4dc83888697045cb228f9e8573111c30c945922a2522495b81171d56133c9618097081a4a7c2868d6d12163e7ca1f9266819b033495542a789aa4b220a3c17902b60a9a066ca8f02ae117495880cd028e0d2c15c9146869709b402884fd02e707e42d685ab069603520a3ca8f02ae117495880cd00a219740fe82b9228e13f449785ad0b5617ac2f181fd1ea24e641a593531b8a034435c8165037e029ca95825528e6051c0cc8edb13de1dc40b982d686970254a3793fd18a60cc63b68d9a85732a3c0ab92b30c1213b419880f705723aac8c48097007e09d4819880d031a1fbc6f9935a8663111c547845d25624acc198918929124abc1a581170d8613b47cf890b1226228c3f784af26ca1434819840d25350d2ea1f9260866300fc2238a8f08ba4ac495984ed019a1824028865d04ea20343f78329255e13dc99883310e0e0d2c0e381fd028604fc93081130a5e1d1426585930dcd0d2e010935327de272435c87bc866313dc959860904ea202c481880d116e175c6b8874523fe498459184c903fa15342a58c410a1621ea194c80b1206203401f86c3132a0d2a15cc097088e2a3c22e92b109fa451c0669033031a02540499562819b033404a844708ba4ac454782b909fa50aa15cc0cd088e00a468980950126451c356806514ba338c2cf87f902720ae2066c447151e1174958865d019a50fcb3240cd80a20fbc194859f01990ca695980511ea24d4c0688aed088a21dc3d2859b08421ef4957947309c205948a3415782ae118466b415782ae430a0d9c72903650bd600c8632840317ec10042778eda09da12bc7a504ad08f61a98c7e837b06f44c84213847a170410942e58476270a101c09304050b263008bbc85831274541416b849605aa153c09519610a3e68a8c7c850b180c50142018bde0802141c3650e3d09de3bc83e084af1cbc5004229887e2a2c21c4191812614fc33e94fb0322338c0324209846a08dc11c89ba8407025c3f98eb2832318541c58c2c830b18545fa417782ee4644302918482ef181c3099286820f53ec237867c80bb1aa423884471be2080c47c404980ba01247ef40cd81a62bb4222405da2c201dc02e8dbf020e455435881a3223603344f2405d80ba1ae207ac46703ed01768b080491fbe024c350802900ba436c3039639100e23b48aa86bd01fe1ebc2e993410c4d017602e916101ea419c049835d052a446c06a895b191208a438b86f080bb01247ef829f00ba041e07f915481eb01247ef810721b603e402e8295223600a40498997028a52dc38c89d717f605dc1e08ca9225901768b080491fbe1a8487182a100ba18946bd82c3058a43d49f394b9016603d2083c0491fbe45840c2826f0d4203e471e81071012450415188290321080e311887511da22641fb86370a4612620cfc6070d52118498a819e8093095c47587b722c2082489d840d2282188c8aa80970092436c55b8ab520ce4c1c238820284af4584104913b081a450431191550092263c86d42098092436c8b083df012e08248b182cd2236026401482a7099e1c7c38b846b2bd60f345e14209812e012486d924907f2113410440c79472119c063404980520a5c871804904ae43d416983ca84af01248b0829721c6189414d911b012e026412b826322c6180435582f114ba23ac47a88ef25ea20ac47d934722960af4161828306760b92131c29712920774a87888e84af026414d911b052e00a413382570c2e0aec3298c7f0dea1a1417a8c4284af00a4af5809912c6054a024c2970092095c5848263012e4e92131c44922a9095e14b90e30536446c014916121ea0b4c1628099012e292412b88cf06120c8c58c8325097631e459285270de1095e88d912d07822c743fe8c6d1656016c9b64209a0ce080e8a581eb808a32920c2c03522aa438c3128ab482af115495540a196c602fc1c789d480c713c404980d50b4219d433987a300c61a3c1d480a080c7024c06a806302c2024c06a85a10a11018e04980d50b421e8c40c801300a2029c8ea81eb0e46080c031818502ae140a101c5a10cea19cc049802104ae2df43808aeb09f6080a0c2c09300a207ac39180d50b420614164820283d7024c06a801323aa19cc33a85a126f21e8c10b81eb03e202842f7940d19d1061604980d500421d440c242018dfa08220efc32f011503be1108219040102860498021065101c6a188330809b035418a804d062605540fc807102c24f8c16c8d11111d013605081df03d6055413e814d02c20c3418a8021009a1bdc10e80ef07720b0401682970512373c63e8af70efe1de436a8eab0a2101c61ae8617029a05540f581df03f20c3418983150042028438f84d919223234038827706620a1402d80a704c61e8c269883680e30c540fc84d9191a013465281df28ea3244189871f029a07ac01080a100e200b4053805b02c205543d18a7b051e18c42898cf689b30c4c18a93e303be01346528617059205840fc8021135e04642f893ff09a206b21dcc14d03d6077c050804d0dee03bc1608dde84ef0c4c15042298f5218ba077c07101de155c68e4223a3d61d0c8f341f7806e1f4a0a3c14701430284b3e81f6814302843ba946e83ef151c05040afabf6008c1dc83bd015e261473640a1814207dc18895d083ef07dc27882290f060ef41db83bb0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x182432e830504ca2f1c19b85dd0d8a19bc82b90fb21f223fc01e886f05c50cde189865d000a09945e38049032e1d1430483370dca244c487886f11f619bc322905f1daa44ba19bc31304ca012419b84e9225d0cde189865d000a09945e38049032e1d1430486450cde23fc3ed82c920ba027c061829b1fa50b26189833684cb00141898049032e1d1413286c505920f3c32280490c120ff475584cf0dca243c47d866f08aa41821fec609088e212c47f88fd113e240c37286df08063ec435680ff07f9100e42588ff113e111c07e86ad07fb14a424f43cf862601240cb82650d8a00143a2905f079e182475584cf0dca243c47d866d0d5a450a1e7c46122850dae6b9876685931034189804904ca1b1400281970e8a0dac1648455088e41821b5c609228e44f43558623050a1c4440142c98c8a1b14304866f11ee23f414c87b712061b9436f82850a3e44fc9b190de84cb00141898049032e1d14304830520ae04f487d86450cde23f447c890311da440c35582850bb6395a061c031018500161898049032e1d1418283fd0806001430c948925a610fc267843d08ea43ec87f86450d860f4a002c3fd062601240cb8305000a0334370843f0d8a1d143048265225e43ac8e0836908a2208c47b890b11265a32132c44d21da191c22888f70d565a32002c4030abe0ff41898049032e1d143048305087e126c00281c9093a23fc87c886f1d520a6c7e640059b0e439487690eb079e1b1413287450c12191469685e1269a23dc47e861f0c4221cc48186e50dbe137438686350592000c0029311085a28541d9836b11d2151224ec7450c12191c0e488f708a34c2408884508937440c8a390f106d218aa228c6c51325100e187865d0ec60ff41898049032e1d1418284031d56133c21f843d08ea43ec880845109331ae463044758e8a1b143b383d30c8a43b221fcbe32bf6215a21ec6ad21de1d9c87e44038cba1d8c02487450f2a2dc21fec0ad009e0a6c1f180d287ef013ca3c43e1abe620c219bc4e900910ae635690ee832f0c4c0248609061e0c1487b82b905360cdc8909129032e447430c9455099e1aac388819b2b8d0f4e3048bb50dc9035e06b8818832f3f443558196866f19141e9831300920c3c18290f70d8a0994304829521ba44a4355833685730ae4187831320b6012432e9129012e448c38886a906b61ae41eac0fd14690ae6187831320b63f4401880f906260124304830f052a43745c39128854f1b94a208ed284f33f748019051091640b2128c6231baa58ec475800129a104ee018813b03671fa43e5807e823f02c42308469019a4b0c08f91512576516427e86191a1e464495b86c309aa515c402880b1146240c9a8926703f60c2c09e8d4326ae205208fc461023e4a7c206903a823f047c276818d08c211a406692bb256e52242a484f723222c8c6e681150279047e2708461019a106c08f813d09c2045c0c68dcd1bca46441849266823f047c13286c30c120f540188469031a0d2c33b936507120f2c9b793a10fce1c3c38586630e7e0ecc98488a311be154ca4a81b310b63a0434488e681630f7c058906d25de3aac267827921920a9c840825128b2418c8688609057242d42068fc500660d2c1c490a10e2a0c3c84742b9823e2bcc4be88ad20ea1fc49b282971f890a9e058906d054e43443a282b8854f09e486480b120da0f7c97782a7216a10348618fc508ba432ca2c906321a20d2c15cc30921410a9e13c90c9016241b475584cf07be4bbc128945920c6434408b86090d86143464584ae84f302c4836948904a3432c22e90c281630334861845d219602c486481579a1e13dca298017003224f2058d0d10162108483140b182ae42d402a90c308ba432c27e9459019a343c05890812192434426a8af3115a203c2114157a186117486580cd21a2015427e94591a1e4324058815703f6420408f86c30bca10347e2803509aa0834258853d0b4a10fc2d58c7b09350836306962f1159055e840860d21421d140ab90791ab219c4079840d1f8a0a9cae593ae82af183436440b18bd6179c2f290d121861174865826f019a1974092830b060e42843a28157016202dc0168403186902c632e80cd2186117486585e50bce17ac1858307214243443a28157024a02c4864820d04f226042d68251012a1e8c65a42798bd6179c6b4815503c609e444385a284f3587c21989a4841b423c861845d21960d8438f820d02ca164c2cf8b891736128c5c9420da76a31ec38a869882af19c421c83fd2c3e2a14032820d0d02164c5a7406580ca024c24240b1816203c421e40cd82ae03342268279088e4a1a13cc0cd088e0f8496182b90c1a09e427e84f722a20fdc95b444981564d5213cc0cd088e0f8496182b90c1a11248a884ed04f240ec0c6807d807e247caeb807d101909e6066844707c24b0c15c933108924544276803f25a6178c0288097081a4a7c21092b70932142c729827924ce07f45dc8dc5239e29945718475236509e696182790e8a201440587b712064d8c2eb91b3053226e224cd37927dd11260fc967d012a21f2210c60d07ef0ca448f43e1819a114422392ba85730334223845105724aea1e5c1150d8a5a3a15cc0cd088e113415c9286877316842cc8b2286cb04543628c7685730334223815723221864a4492c328b24adc30491510572) (ReplayFast.packedGroup 6 0x40da070ceab099e001409f85270ba5031e3a28eab099e0014030811505360da41c98ff5087e3f2401c81430fce1fac45188fb1a8614f472a903f1be240da034c29b060a32bc0028061022a008c18986a71fae01a43a2902f00820f9c6cc886707264b82034c29b06263f5c1828caf000a018408a8069205e411402083e710ce21ac08888a311f60bcc6a183690a7a3fd46968e55206d01a614d83131fae0c146578061000a1d9c372891310de0b9c8148fe91bca10fc7dd4061860a01a414d8023000a0c3c0638763031201840cd8eab04461d140709211240e074422e85c315ea554462e40e1860a01a4002829b018e03847ff92050e22063431f40e1860a01a4187800500460a6c063818904461d1419780e11ff5088e3b1806923d2478c11191e70d5211743888c612b3a318a197c30f00461d8c354845d0931066e03491f123e647848f787470d52117417f8c6080c318240309211033647a2030c4f5008218241f3886d12060cbc8f1822300c10cbe27a80410c120f9c43689030e8a066c03092048337118c1974189a42e47ac801921301c31d1c2798711031a175ca1d8188818f0c14034829b0046001419a80e123ea485c80180570c321bac3018033018e4832070c30500d2182419a829b000a0c3c0cd91e123d23fe402b86190dd61c44019838901c1066e1828069000a13b4187829b066a0dac3a2834b20021aa4388819b0bad0d2e1828069061e001414d833506d60d2c20c8057000a063418280690c321bac90587110c7d0dae8f791e31ff6015c30c86eb0696480a19bc04f271e02b444580d0866b0f7c4d640618d520182197c745288613d450f886d11920744413852f0b19016608880591f6638bc80f42a7904a4b52132c11125a9097e322809f2756536c12f421381fe2792108d00320423fcc36288b90dca4c2c97f406180c2231a02cc4f500b1083e0e690c9219e0d2c86841c9839207440e690cc8393428c0e79270820f40747fc87430d8a0f4a070d1e52c8e406a063c711071102be30580c680bb180402e40a98392177459b40598c1e04543628b3480470a6c187835b04ca016c02c8265052a0774107835906b60d4c0118617061e0c14189826706723dbc1c280290de21af43d187af030a213c4fb811902ce3aac0578819015210d448b806514b2158c80c40af8d7a1e8c0c287af015e375c3fd852f14b102be35e87af04261e8c0c2878b1ede015c30b808b04ba3f642be86eb12e6105c49c821107e2274407089da80b3099416640238046016416640238406024c07b810700b2001418783050cfa0a9c1ae93b710ae031428e8023015e168427a869c80472a5401142a7820e01dc18783130e71041e08382a685731efc73342a780b201dc15c82cc84cb2a7c42b410786a60d74002830f01aa024c33e83351245016602c8265020e0352132c00506a60d6402c94fb06ba071c267818d027e1fa43e588d700fd016614a835906b60d4c15382a500ae001401980770c2e0c3c182831304ce0ce415c8265038e375c10386eb2872168420b84cf030a19f408c8a27132e1fec250840b00b21f3a132c1dd00ae01dc30b8267065e1bac132841700b604047b78dbb030a57ac2d489391b36101c4e0432f8cba00a4447808b0d7a3dbc104832f0f461ebc1c280ff13d23ea442789d713aa1c9c2bf871a854f001403b8359041e0a9c15c833701f224b219bc18d13690ae69c48856854f083c30b830f060a099c1ae82a7020f024c08342a784ca004ca7d835906b60d4c19c80d51032016caa880a9014e04043fd8119122e29640328563237d083e30b830f060a1e1444680b30b2252e47b78386800b0d6c0024197812619ea031c603032d0016189829b000a018c7ee820f000a0c4c031915305720a6c7ee915f061e44ac182910500921ae4a8480ff066e0a9c21f836921e50cde18980051b720c3c895804922b61d8c3a38857146d083e89c915f052a438457c820e85931c4402442b986260014031829b1fba419407c86b9021654244f242a79d56133c301948922ae2e043888bdc84cb506c08c8734832f1d1c27782a680c70a6c1898063059a03dc42b8203004603146c28db313623382031c29b00c6024c42b81072711018e13d829506b20d4c30b830f060a0c4c133833900b607740cb953f194a53ec40c8063133a03549bc80a9135e0464aa88171122e019452c85632245065e02d899704f6065c1038d25291250e428b8be7295d065e30b8267020226bc08c8185094a09ac39a87af0116059c09e80a11596418209ec69b224500161898049032e1d14164813d000a13a40e4c6090dca510476a400586260c140029057027a01240cb83cf20aa13a43b3413d827a0c4c002905d0092065c182905706d60f3c82a40fba7ca0af407d8a32827b0c4c09e913706260c3c32e819700921d14002813d066e0c1487c82c904ca0a14485930911465774875865b016e397c72a913322b22aaa09ec2c904ca0c4c02481970e8a18241828eab099e1b9448788fb05c60ff415c8767027a07221fec6690cda191c23090ee879f0b8c1324337840e1d8c3818da30a122c12171c30f060a0a5451d42c9800a0c4c02481970e8a182418285dd0d8a415c09e866f11fa240c16485d70e22440a164c31300920c1436284cf05923aac87c4265800a0c4c02481970e8a)) (q (ReplayFast.packedGroup 6 0x447474b891d0e6d01168918093002632cc89540138026030c89180290026276407e80ff20b63f44022937901aa4e940638dcf29a6059a063cb6d0cfa0b849dc8b50818b276410186d080270314014826d2246004c8908443223a53ec0c880d5103255445768064802703143288013223a115c893960d224a012426e8d4521ae013c65280932645031602c802920b6448c09e845b08be4474893838b030a265c20f40c38126080c33e93b70da102be02c83c90599021604281a080f3161c0454075861e1c7c0348267009e36d41108227061204c403a8619012a01e4a2984b92aa252ba03cc04f098501d608182a100ea040c073891a80eb099c0278db501ca040c07480e302f60a44649840b082501a6133804f1b6a05342614063945201d2030c209139626fa02cc22d043654ec3c38775077a0edc35e888e8067191c067402397d21f34061400b81e211fa002c00500b2002c0309647015e002c011874500c21b1400280e1006602bc005802300c60184002806925aa20c447d8855103a1d1430482a7038e22fc1cb91c50c8e19a416e82aa80d300cc03180af00c20da421f91c4806702bc00580230e8a1824030800500b200cc75584cf00d1008e031800b015e001402c8061004610fc03c83692c8e476203cc0791d56133c030800b000a01640198cce80f3002c030800500f2031496a883510de0b9a062c06100161b14057800501c20e4c2454079804601840058059018e0012031c023018a00140308059015e002c03c86a700c6031eb23929480c7018c0e6811509ea3662031c6c50066045486790af09ea018c6cc83e701c2072c433874129360992062c02300f21a9c030800b0d8a02bc02c80050e8a03140709647215903163a284ed0311030607c80c080f30014030800b00f2182475584cf00b200cc057874500d101e6005800500b20184b238079291202bc02c800500c2045401190cf041e031203cceab099e002c057800500b200cc030811500460c3c0e480790e8e22e430190cf018b063407c813a80f3591c965400b818e002c02c8005031a031c19a92970d56008c35380c500b20d4c1ac829510ae293c8d689b505b62042005c00500b206340198061022a3aac26781410fd21f2c0058e0b17d2431a005c00500c2045402c80331d56133c0a087e90f9623b43f38111261202bc011830f060a10fc0058f211c1617642ed899323a5002e8ed8b1706d203fc157800b00f1031e19a800500b2008c94c818d258a001403081151d56133c02c8033018d02be0028059031a0c3c01180af24f2035c92d860b000a018408a83131716504206bceab099e0c3c057800500b200cc030811524d60634063c0c7028102be002805900c2045418780af24ce06349b280c781fe06ca057c05900c2591c0024069831a0f2a02cc0610536008c002830f00b2414481086c500d23fcc1b492d50222242cb00904c80d30c3c011829b00b240840028305062602bc13c8069209902be0e381cd117e3f1a034c06900c2008c14d805920a21b141879021000a522421f90431f8e3b9ca1d960080d30c3c011829b00b24084828800506261d8c82484f303a21d1c034843f1f8e081c57a845f207901a618780230536414400283050422180c826405980c20a6c002830f060a0c4c03490230c12016475584cf015e40743a180c7087e3f9c32381070d5a4062063cfb91fb200e445c40af85360c3c03490230c120014057843f1f7200e480c82e312b211843568c15202d02be034830f05360164a44901b00c2408c36280051fce407cb00890b06ea189414a8fe280b30a6c187806920460184002901505ce219c438886d0fe2240c02c406980c20a6c0118005061e0c4c03480af0d8a18243a280e1018e035c7dd81cd0312207c2798fe920562a4c17b825f2049035e3a286091d56522426787631fb2081c0c48af51f8611747df40c7800a02bc03086c50e8a0384034829b018e071c0e888bf01ae3aaca4484cf0ece3fba070c04109ea0ae206bc8bf1fd20d941fb9024818f02bc3a280610536001424580c7087e3fa41b482a6818f02bc3a2860900c21b14034829b1d56522421f84cf0ece1b947f78cf1121e23ec98d8feb015a035a057c069000a018408a829b00460c3c18980af018e03847559489087e133c8258ff503a21d241cc885310b24c243f782af0006050a070d02f0082182c07081c703a2412c45f8ff50c8e066c50f8f5510ce21ac39e930911f64ce481b8549066e2a020cdc459207d0386817860b022a13ac6cc40af9f9207340cd9489205e02bc0708ff483373f243b1904b040e1d2453f40e18c16119c26b8a2b2096027c5499036818f018414d8369087e3fd2034c29b060a32bc0308005062601a475584cf0a06031c07086090ece1b94485890d121e228c47688fb0312066c21f8ff10d561c44b4685d90c6d066e03080691d56133c3b3829b1f823ed47e28d430a7a395435593431f7e111c7de41898072073445c40e180d23aac267829b060a32bc0028061022a413c0708fc9007207340a187eb11f61aac3368461207d0386300800500c2045414d843f1fea1aac1b4864707c20bca063c0691d56133c14d8305195e001403081150e7a1d148279045018e0bcc41a8831105e1fbc45588fb11da350cae9853d207e1aa407081c7039a16a47e48df1066e) (q (ReplayFast.packedGroup 6 0x16d42d88531116a22c4478890d260100e669c80c31a7e096c69d80a91aae1d0c1168d610072359427d821d1a961864497403989e608bc69e874308d216c44ff88c911fa3c9c6a680b70cb6232c48981cf007218249a588b90bba354c9d593eb12fd0876272821c815334e40618d3f0c1216d42d8825f1ac200f423384e907d221b445a82651a960984298897f0e2a02a46a883131ac9099612f8d6109d200f4304846726fa0fa2130c4e90b6a16c42988715061e354212fc25b1a7616dc2da85b102ae34f432284551ba2220c43988b511ee097c6a593ab12fe0c546b284ed04ed096e2da85b104b635841308d5709aa348c45288b104ca13f46b284211a9609de2988715000a3542132c25b1ac2135469188ad101e3aaca2b8d4a84c311a426d425b807a096a10ec21d1c12233212fc5b71ba23824442425b88ce12b211ac4e51a7108be04f85b70b66114c214822e843b11a443240c39a72030c11a8d611a8e00f46ad84e9043908d60618d470c2a34e41188d3d013e08d412d87111ab5096e2db85b30b6a16c429888af116221cc486864b085e35342ea85dd15de3b0211ac4cf09da3a4c6b242318ca218544fb838a843b16d42d8821c845f16cc2d884530b1508b62d985b1120a119427794c28447183c73393cd10d2176c981421d8d6a399a10dc6110651030e10d821d0cfa11bc061821b043a34cc69c867d044616c46b0893b09d22e0a061c21b0cfa08741118d3d01863582111c46f29f5030e10e80951a72030c27784dd09ea355c69d93fd1ac9030e0618d4d0c9621cc4338883119222a469c821b0cfa1cf410e80951a4634ec1118d5727fa0b9c6b242238b6616c42258588843b086c061867d043a383ca3480d52772223a10ec0d50b6616c426f421b934e030c04985b70b6200a45bb9469296e213a061d53f04363124061821baa7e16dc2da85b116ee578c5c640c392da030a108c44d084d083e26293ef0b264d4a105c74309ca2052104d011201a11847db41f78fb213120f4c3ad054106de01f932704e9031e0aa835907e9023e124809507ba021c04780cf018d06d654d81b70369078e3c7957e828f00a416a888e81ef0a3407b405980b2051a0e8c05919c9073602c846c8397016434a41c980b2082a0ccc059033106ce02c89c6834701640f141a180b209da0cfc05903d1066e02c8400832301645ec418980b22d220b5c0590461059e02c83f282b701640ad414380b238620a0c059108d04f602c83a682770164176412d80b204b2035c05900d504c602c93d482370164117410980b20872083d531096a531207dc57f04763ba49c381d881ef58d451e40e1852e077206cc08b01af1e7c5bd40c5826203dc5b780e101b22ccc062802901ae294408d835316a21f8452a8d1681ef0d6c06240e1818a0d6c06b8c49018a0d640a940d98692031601480d701b21bec062813b01b20314b0486f901f61492062c0fb14a22ccc06c802901ae04240838b6d0236022c07b9585127e08d45a880c504fe0cec3ce8861107a1bcc5b3872116d6038497380f516e1036607d80d7027a0364083413d96de03ec5288a110277312406b413186b203ea08dc11b06a6046c3f083fb1579046e1c680d7020e042407b83db17e6022c5a880c5072a2dc4398890101b303640a94109820e03ec08d8c470262016412580d701ce345455e828b012e04240b585248263041c06c80d68237035c08380d901f6054a083c7e1079a035c07d950f197600a45288cb516d62dc4045852f16de55ec3d682190d060b5461d8b4081f74dc404c80d701f60a8414486b906ba03ec06b96872b6a02544ec8281183d03f612a8da081f702543f0809501ae0d34a518363296624943c587a719760e6c5b78b6d196a2dac5998b711682022c37685b10d163ba4352854281eb15fc08d40d781ae03d407d825b16d503ee2e080fb149603d207dc0d701ea56d40a940f58f92035cac280950d8e1ecc0a940e18f42016437c83c90e39035e5a88b1f05b6276404986b281a7098415040cf80b21c8a063c249084902a623387450151030e10180d4808b18c4995943080270c740028318800344a406190d7002644ac891800120b6067ca6794568003448c063912100024474022848c818f004c89586a90186031c7e890d70c8a111c63740c7800244742069123002644ac35480c321ae183488f8623018e0b2431b40c78c460f44009912b0d52030c86b860d0002447447588ef11f6031c874934506ce017422e9121224e055ca538048818f000488e804b0186435c02280132256389c9d2905a818744a489180c701864374009912b0d561804000911d00ae0bc447588ef26124bd447d82ad1be243a4890802927ca0af468e840d05f603ea063c0130d7244ac355804504263f42061c2971fa20a540614001802644ac89180011bfa435a000c0c71fa20a5c86e91290c4a000486b8d5f100e23b44c791228003004c89591290d564374305800121d20bc4475930925ea0ab2000d0dd2252000402280132256119c5f1905a80031894009912b0d56182c1788a9713f623ac477905b00024bd447d8e1b2bca0b0c32189a2818f004c02280c721ae44ac89480f520b607dc2269121015a013c06940c7802644ac92484592245030e0d19108808b025c02c8045002644ac891810b0fca253422384592242) (ReplayFast.packedGroup 6 0x7a63298ec1020219ea0f3c7af2649009e4d380271b161722013cd9d03ce0b344d3838b0c2a008469a934f082e19f40da8e9528ee0ba44fc84b3004e342ca2941e7934e1c7c6ce8a0a839f01cc33e41c181324f120dacaad0cf9068e16680d5011600a40c286150042197419c867d135e52dc0a28f6f109e1bc40da824313ae27a40d187c115ca54642918725144506d642780990a5e1e320d1c9d713c627a403280f4833306644288a070cae123c5024199950e26f454e84891389065e3a1926480bb1ab41094033a22200cc02e40ff88c20312019c0330d62445a019c0332232010e22c80c4806700cc87380ff20b254fc1ae90d5249243541ef80428067065c86a80ff20b20f7c01991192492010e6a2844308ae443c88a86512c1a1da2019c19721aa010c22c8032832f03fc82c80c5009e11642219119221e185c05640ff88b6031202ed10b2222445c07f80c51f9e103404b910d032e446402e8461221e07ac82c419781fe3f3c04b840d2222445c358802904624434888910f08fa11c424295eb16f103fe88b911101fe012438f871113ce445c88886b10126012438f930483230e7c4d4415f81b207043ee85fd056e53220a7c14f06723224049815f0ed62fec37888d7112e1ebc297824680e34cdc205862d00e106263d780930042300435c415f86723224342814f86721dca0a1d2bd0e8a4afa09ecdad2b4501f6301807c827704044d7412d801e217208bc0930042365a082c2c3128636a2072c117036d034e0aa81b4801f003c3e240d1801e1ffa061c00f11c901ce03980d1018600849dc80e50b32168406981fb111e00a40d687a30e3e267c33a86730e9e3a4c0aa8189184e131c3428afc81a7030c03993b9111e03942d080d1018600842cf87a30e3e0ea40098105133e09f43a786730052062409d8cfd0b5e034a094c099049207a2082c3a9063d0396b3b83a9114203440618c8d01c9039e09e82a281cb564402d407380e6030c01083a92cee3244072827d06ba077496f828d05aa35f43af87a31d65039606880730752324464695072cee030c18f8317029a50bc484875f0f46016a039c02901ca030c2cf83a901a200849dc80e7063e01cc0fc81550f421d54a8981530d0a0dba039c31f062e1bdc0af81a302760b5c16a807305120e02073c0e50186304c1d485a11d56039c13e810512963acc16a4105a17a0312073c04f26f20d745f18d292cca0b52072c5991bd651a42a740d18752039c06882070b420d6c2cf80e481cf039c9dc80c3020a04a42d0956a82530ea41ad80c300b659da082c0d10752004c1a480c3099e04a450480d107520414009412980a24e9499883a0820b0ee48ac40e782021e8c4cf967b0d6d034606880e7128e03443ad80e781a2167c1d4955d01cb0d6423540d18196030c16640cb82c23a4a061d4a9020a039406180d101962e441d493b9020a039c2cf809306e61f7c110889b0b4214ac34e4105849654ea068c59f0bee09b49bf81fd23aa25944af89672b122582061c24b2a7902d605a8093030a030c68c82cd0e3e00a4a5b80d10ce2284ca35806513721bc2068c099030a103c166871f135e11e41ff81050e1234040688bd1075609740c89592820b10cc51f40d18e1234040a78aa8818702d40c280c301a2024c0fa85d1059a040e38f809908d5034606180292bd616b2061c0292bd626bc0c2840f01a2030c05a80290b5228bc54081032c7e0112081c06f012600842198c3881a319442ce859707b2588c1ff856a8187024c0c28651059a19fc060c617053902d60c28418805f103c022829c803b194404980210cea1d6435e86910d1e365c21c8c1d016a07bc2a0820117de007456d802e816f430c35590c4815b19440cb8ca4815337045b540398c821dbc01c406b8a262f6c28a4059830e0592018c031018100e63b68106806f18141f3400f9a7200dc00784e91ac1003e69c80391a8e02a401b84ed1aca07e401c8d47006e133c05492d30bd6014469c84d51a76055c998800f0b6e16c49fe81271bc6025402c81991392095438f89b9190900de05480391a8e030c69f8d39006e3584028806b1a76348c45388a31102242c05684fd1aca3e7c4bf844903fa35343258e971a7902b669188a510ea22b44078eab1a96356c4c58d2f081a58e4684406b815200e46a380371ac201442db85b30b6a16c40ab84f70dd617ac0358c69192e323c26089c880d700dc6b080a90072351c6ad84f71a7216dc2da806b18ca12cc4fe406b89ee4cc41b081f727de083c2a6812904b2050a01bc0a91a72030c69f80391a8e00dc6a580c500d634ec2268d3d0a9258342fa8f5f2a2a3592035c043041a348a01bc0a90072351c0618d3f1a7201ac6848037015a1b2c69d40ad9a1200dc30485b30b6202dc05683e910ce21cc1088d3d0a920cdc62840ad809e16cc2d8844d117e34f405685492c1a03449c783370caa024c074947d17ae32f49b582dd184502de30481c703f2299c6b2406b8072351c0278267015234e40618d3f0c1216cc05b8d65039e34ec08181c703e6079c0fe806b12fe1d1468d8d53025e00b421880ab1a7a353422686ba8207099c062844d1a7a02b45228103020a04b404141cf809e16cc69188a31566242c69e8f9f015a4d544bf40b78072351c04b804c8153355c11a80c31a7e34e46ad87430e22)))) (q (q (ReplayFast.packedGroup 6 0x7a607086f082d7185c002805304da194467f86510052223c0a38de90cf251a46e7822101d60a340038d7d0882049c2ac41638052185c186800504da058c32881e9111e37a433c9505051a05ac34241e98ca200a430b826d0dea1a146218a7b0cfd058e0268617061a0014029826d03d2053c0b18673262e036406281f50ed632dc2ff86f117f607b43c041f5800a079a0f4c005111e54140f3c71f0d09058e19986f50d09006e0b1801a81c31e3444780290a5e57ac427404b81c2223a00dc0290036005c00a81e903ce056402541e783d207d40f3956b1786079c00d8017002a056429680ca83d30d6c0f441f583d2011c1f141e980a6011c15141e7808e014c15441cb95f244e427692988373072c0ac401d8ca219fc33d87570039013e30b804e80c70c94031889083332d7404989d6820f2e8c5e18b5f00d6561a07ac14b182603d40f3819900d6052c68a8029020e0d4c5af8a53118614cc0dc80050d7a1f743b692dd2a9a0bec32982cd1a0218545f2829e81eb079c0cc8a5f173e052c19c8029097e0fbc5af8ba701ea24cc06240f5867200a41f78ba7097e2d7c07a808b0f2e4d6403589e7048a230c29992dd05d60bec1a48005167a05b468080c5053e15ec13f88d50b89079e0cc814b071a041e5cf833900520d4c35e8b5f0ede1db43d188c1174e11aca57855f0aca041c5cc419982960ce468a802906a60d2435e876f0f4611aca5782f505fe0fb41f58a791b9e07a413f828b194e00b41588a59280214bc59c88bd16b5052e1a980e0823b345400b8e411c49038603580e106b62f0a070c06b19ce0d6429780ca807f00fc4e940cbaa522972035c09707c6025c0858d91005251f445f82a280971af43d7846a807f2cc41708b3a80232d444eb849516b900363c786650fc5002e006803f012e1a8c008803f012e103414c800d09fa13ec00280e10016012c3b1806b023a052c93a927724da497c065926e82972b841c19097213a1434128411d8ec646048c1917722f645f4065c7430a1a2e4a035c763234e46948d48cc30e862e4a025c40d09f612dc289959f06a62f0a005c00d001600fc50b8011012e0a6427e8485273234642e5888e807f0044002800b01c2003426780970d722c0c1678001160645e49359267142e00fc2b785db2b9d004638f800b01c2003402584fb09fa289404b840d00d6567c68c8513023a4974935926924c60044933406b8016003402584fd144a103404b84fb099e0574035925d24d6498c93386230d860022035c19900d61112025ca250002025c00580e101321ae45818abb0222063c910400b881a002c01484828017002c002871f0016001410c83c501c2025c20686b901e628944f9400b8132012c136800d081a052c00580e11ad60fac0658b031a6d002e070814b1ad6002c00680972aa203540fa831e829709b4025800d081a0fac06580f3012e03840a5939903ce26da0a5c0e10d7209b4025800d081a0fac06580f30aa1032e2e3869709723782005c00d09fa1034136804b019637843b885c9265e0fac0788d4900163252065c1510019002e043814b0196002a0fad39905322c44a92888e83bf081c0ef40e184da012c006840d03ea028c013806501c1028e34880a281c307d43508097081a0034933925d142e49ac31186030c6e23ac47988f511e2228c45b880f120607dc00080e1123e45e2070c00501c21dcc3fe86f083ef133c27d84fd24c6499428686c309561b7429841f5812e009c20681eb0cfa3a54222926724ba188c0e780d500b61c7c40080050fda45e49338a172c75028ea768c2f1bc20614328833f0c9212f4639400d81463a4c0064111941e317a006c00d0e3e289458186b91745028e755831f001b0d6c00680270d7202645818b8500ff225452e400d809602640068aa728722c0a006d5db0d71000e85290a10c0642143c0800d20d2000c7dc8193014600d4406880710861f4447681f500fd000e850800d20d2421460290950c061e0408884cf09ca135484f909d2bb6055c36b90a32136426429e8645088e1aa42e988eb11ea21cc407842d000609d2088d0a1001a41a484287811bf6176cb14400da14242143c0800d000213b408890950082088a088d0a1210a1e04006800109da04447dc829720e218940c784a9001223ac479840d0d861edc45b909b212e427429d95010b8642640ab909e822300042769085031e42843c080770f76256403f400da10a0c34006907d1f721b140fb84e9022242520fbd0a10326180c3c08f330f762454486807f0f8e23b41a281f585c25a4a088c61909ca516484f400da10a07d484a861913124284852830d20fa1b14799890b001a0a5c838400d82224bd41918d31001a0a1a0fad085214a1c54186907d09d20a5c546907080fb0634276807c8347184438a95cd014505c655c8a90806f206ca7e80368197072c6d74081979e00841668615030a046404085550cfa346476080cb03aa05c420b82992746068a0b8cbcf00420b3430a8185010226bc7498ec106260154aa18151008b05c4147804481972f3c06582cc83db02fc04540078e3e04043ac805b000e025c20c8eab054502b62428dab1969013e02780ac825f04bc18d41e183c207b408441bba71a093c0dd938f03fd00e62c7803883e70cac59641ef88c202c20f5c38b28ee11f2067c1f1019d) (q (ReplayFast.packedGroup 6 0x5414f808901223b040498021182e022c04980210016035c2df877a802b0d24071810d2bd60a6405780fd01023dbc0c2809301aa185401080c51d8226bc00a80450146105c318876500c9028e19c81df0146316c0ea404587da28b427b8045082d028e0ef90c1071a028a00ac0fd023202bc30a8ec101c60434af58081030a0014a2985ad00f6005414982c30eca01946f3410d815e03f40718615111103f608080e3804e01a410740df888a0ffc0f540c384660312058c2e50482273a053c09902aa1022051c1ed0ddd020e35885d280ff005c3308b0a80831d846af95b1226d00f63558016806f025c03f919b006e0134869803d25321034002924f0e3e4b140518bcb07a900f6962807f233600dc9678097009a434c01e845b179627ec14b91b8806f01fc8cd82972372012404192990396010414d9253006e4b3a041c07f23360264024840d000a493c38f9253258a063c0518bcb157501fe041809900fe4a649248d4525324b143a6928f08ae4ff4966408380fe4a640e58d4480ff103495392cf258a188c273406b9256249a034c097012606b420c40198162433a00bc235173a005c1a483cd00d600e45d18a5d003253fc1e68c870306223c12c80e302b6043200cc039174608d45ce801706920f345ae806b14ba0d04034896b00fe006400d827b014e223c041888b16f2030c5c79503172e10ec5b6842b083a0fb408d922a8187005c1a48235173a0f3401c8ba300d6149c52e40a780722e8c11a8b9d002e0d241e6806b14ba321ca7f407f80722e8c11a8b9d002e0d241e6806b14ba25ac64994fe80d70d240148095126e223c0758c3f051202340bd8dda80d32e1403f8039802e08d45ce83510f69005e01c8017046a2e741ad83591746297429687c3170900e611a8b9d007201a471640399676005c1ac8a5d02da0d6c5d1806b16ba01a419c83b3046a2e74045852d170a149c5c7834700722792035c069046a54745ce4069802e0d6452e8235173a01a42ce8b8506b62252034c01706b229745d2833916760ecc11a8b9d0116029c5ae847700d21e4cb3789e510ba01ac595835b17461bb42968d17170a0b2c2c780c30e4a2e5a053c353002d01a60458b3b002e0d6452e816d06720ecc11a8b9d16ba0d6c5d1852d0a4e2e1401c8b8e802f2cec11a8b9d079a2d740538a5d002e0cf41418ba2802f08d45ce83cd014e07fc44789e514ba01a40458017170a037c63d8133011608d45ce83cd16ba2e9423b85852cde218c3fb822d03b5037e05383f514b9005e11a8b9d079a2d74014896b01fa173400b8025174a373cb3782a5056221741bc8b4a814f2cec0b68235173a0f345ae833b00d2022c1d980a713ca043c01c8b8f0a4e08da01cc2390f8600e41b08ba5172e2de4b3781b101be04b2087c235173a0f345ae8b3b0676061c034808b170a04e4019801b155e05940908b85030e14b46b189191745029e11a8b9d00d2096404b810b021e029c59382a280d308d45ce83cd16ba2cec063824f14ba0cec0fb80972a7a042c0879551018a05ac15180751d5601a40dd8a4683ef08d45ce83cd111e2d7459d80c714ba0cec11f8073174a1e4c127802904862e8c1238b850b3a05841ce8b4b045e0f0c68b885d04fe21246f48c29054a07dc9f294970cb2156c5cb4247818e14b452e4243846a2e74063958b0e42358a11bc71f174508d611a8ba30a522e142e0816f179108d614185c108f62f22117c3bf154a2d2c0398391174908b60f68b6c8293035411940bf846e02fc0a442238bda2f8210ed4af12aa11aa109c16106b605545ff846a81473aac02b809300421ae401380a300c9084627284d5256904a6016828b1a39038604980d50d720d7400282110126013435e87a301261ae40a294b702321bc409480e084231a3465180730ad21ae2107c14b18ad0676249819c819707fc065420d81321062100c1ff0f1905d6002871e810b05d4042406980d201320ffc06b0fbd00ae01582f48143071c05041f786fe129a0fac8170a29067605f819c83c709b42f941cf83da279a0dec57b235d06b630a867d012e042c23992d282c701cc0a7867c827b040409e41498cca078a08dca6b1a89039e4dc9628806f181401b40b38de20fd4070401f81ce007c05987a90f5e046c42786f10a5206b208dc6f102ba0382073c897003d02ce00f8029003609b407380b31a5214dc37b8151023650f2059c0e7003e00a405982a302371af416687a301035af404040b384da007c073802905aa0b5c14580b32bd605246808b9104ba046a0a4c02905ae0a64073876b0a6605242f38a84829300a416a801f18263b02059c3590165039e30b80e7003e0404b3340e783ba0a3430b826b07ae14dc0b1401f8cfa06f4039888f003600a400f8dcf02a2039c74982cd2879007e44780290036194c33d853f0c2a1dac16688b3003e0e02073c88f0052006c136814906b214dc6e78d1d051602ce0ac80b301cd06f644780290036185c0de81491d66373a0dec6171d66058a0b5c093039d058e0148617000a014c026816302d6223c0a38de91b9e252c1468151024e06f4ab581f5000e2d4c02d41f581161bfc06c858516b25af4912416b82d6058c02680290c2e0c340028053133a040433f864f03ea0b54a348dcf129608840a8812701b215747498b59075e487a0fac0050e3e) (ReplayFast.packedGroup 6 0x2a24048806f012600847108cd3021200ac694802c8057265c0154063823202d400e809900de102c4a88765296e00b2017c685139900b604980150ee607a2012c119016a0074048840d00de00544cb802508161d943fd8c4501da25ba012c015003a0a5c4cb8f6f135e02d4048809901260084012802b126a00b43498289107e373c158830106da0eaa016c3ff02321034013806f002a311403884cf005a0c2c17c402d802a058c016402587fe005400e8297132e3dbc08c89af016a024404c840d004e01bc0498021004a00bc6228a2900e2018c265830b03864e540b18ccb005b019460d4025932e3dbc04980210d2602846258025005a21fc0974025804a03ac26581b316d102862508df71c82030a00ec0930042005420c87f3003a028420284070146265c15180e11d56015c09d8a1900560c240c0828f0261028e00a82a081431fcc00a82a1003a0054a1887fb0eca089c318899719520a8a04fc0270c2a00541c580df088a0d3c0f592f7081a333438f8d7e813b494c91a844d247d00ee01c80090062021401d8097013e073201dc039001200c4042803b013a5a444709591133e26ca04fd52f0ec502763b184fd00aa0f9404f80251d9a027204fc073144102764cf8017024a048c9f98353029a022c05b80a10189021604280692d7a251409e805a810b005438f89b9174d00ee01d808d0076005422780690c2a002c04e84cf09f60214062805b1432028a04ece93007749a40869266806300c401c8009013e00ec04e819724d5027e39e826d002a1854034871f1d2613ec33e80c51d8204644dc87fd0146027c0b081510016057c68040a3802a1ff418680e1133a0584a0781cf2135027e4dc84cf010a05845294059824e24a49f7403b813a49a2018c009007213f407d8eab2d7a02ec8c98031255a055c95c92c509aa1b0c38880a280635af48c980bb09fa1cf41368055083600ec8e8803102e64312018c0a509fa5af4018403b883602ecb5e919309fa1cf413680ab218a027c018d2c50c0e4d2440388ed101a1f6c01d80550e223754b1d92a10bb610344a0903d01ca59cc018812700b102ae27e805503f202ac0878ecc81f700e400480fa821f02542d685ab155e314c198946e808b13f402a945903f217942d685ab2cfa0254a37804527fa314c3b6937f1b3503ee05d96bd021902eeb5e92c124ce1d14961409d8d82050a042d01922f2488493592630d86068a004c039013a002418889b880130c440048315054501b639986cc801303f400492c3232a58a4311840d2545002603680fd04d200248c88611061609cc903808510161b1443f89030dc6139407d92ba80130a64004865d0d561ae411b400980da03f413480bb00121394072887f021e188cb1491932d7a463a087c0fb081a4a7207dc1fb0132236a072c4d504225af495c40bb8bb658a407e830b186d002607e80a30012188c20691868147180cae68760813b0c541bd4085a56e13544ae4041813a20847404039821e4a2403480290082051401c80fb010a0a5c813810f2512005405d80290082051407d810f2512005491680a3111e0a241068ad88147010407d8085052e043c9448015245a0d8c63680a3136901060879289002a4a1c034804112f6279a020c10f25120104034801701f6021414b9027002a02ee07c82df21520d7405d404181f6021414b90270082043c9448015245a00a43508093296e1af44cb80e10f4642a407c819917f61c641e08cdd24a9028e18a80a2810b03940428133021e4a2400a82a300ee0104045922d250e03ec01480970132009c38b8b9f023652dc34282890de1046e4f38205033a0312072c10f2512023600a871e810b043c944801501f600a404280e5011a05142d380ca811b4a2400a922d0d0a0a2404640e581ca043c94480151c423152072c085250e043c9448015245a461489885e91016211415180e5077e046c0879289002a260a08dc5a706890396020810f2512025c013825c811b169c1004085821e4a2400a93708083043c9448015245a03ec01481c71976046c0a2814f030e05541249131010a46140bb804101ca06dc94181150da647ba042c093245a0a5c07090272ada42a407c87188083043c9448015245a046c0a78155049202148988187005205140498cbb038e03ec13482a3230a05dc046804101ca06dc6ec880d2506044c3f78a75027e133c9f78983028203ac378411b80e6043c33e928881f7043c94480150542025c8d580fb23860b1401482d3021e4a2400a922d058e00a4a5b8997028a07cca4985bc81f7043c9448015053a0a84014820305760774131823d028a260c37840bb817648b400b804d111e028c1e68c3d143a29247f684ff0116566c07d839b1635043e32e9287021b1ae401e40fd812e02640148297000a015c20680fd021a223c0a281e8821b015c00282970132103407e81dd0ed61ae400b81e72c9903f601483cd0e3e03f401494b7079a01fa07ec17d1a3903d61ac8aa881d300541a9835b06b21ae4065852d020d038e85686ab215d01660e3805881af253c16940af80ca077a051d027031644c2044c6ad002d01160748259012a07240e8804703550056071809306a60d6c1ac81e9015e0114071801500e602041ac8c4900ca03d2040c6151d8251a2022d68701c500561a980af01fa001407186151ede))) (q (ReplayFast.packedGroup 6 0x2c02d4095804230e2049c00b1b8102460058b62811f002c40c40898016223a042c00b2ad5020600589f280f7002ca9b407580160352038c00b13b901be00589e880d7002c4f14069801626d2033c00b13cd019600589d480c700842fe405d8016274202cc00b13e1015e00589da80a7002c4f040438016277a010c02100170f9400540018086408400e800120321ac400b404580d20112028ca69063d013e929803d24a1011e044923280574b9c00b400b808e002c0c9802a808f025c0ff810b07b6120403a82a28017002c034964c8057025c005806922d9002e04980168003002c8bf9267005600bc0219275013e4964023924908ae110c937926119720004a8a9276808f00ac0179267008649d404f9259001645fc4bc90a0808719740178b03002d002e017802b24ce010c02292750016017480f4045803a027a021d26724b2010c93a80c508b6110c850804f24c1010e933804324b100ae933802b0016407c062806924ea033422e926f02ae49b493b8609008a00040238005244e28940e24047808a0004029802b00d249d4062926708ba49bc93b80cd02ae49b4498917e808b0314015804700a2499c034927508ba49bc04a826d28b2011427e81f90c3253c44708d93058203d4a1e40538056002c80f819307c6489a023c0c50056499c04990a103de30c422f92750a7249bc003c015000d00ae034925924ce010c93a4025a18e00ac00483df004a1062017c01d0d710096861829b211600b404c8717004900b6863802d005700ac835402d805e422c0c98fbf031e418414b90732186019c016402f805641ac017829b1f7d00be015906b031a0c4c830402ba9ae0026854800920c2431c015906b0c22247c40388ed005e06347df840d21863ce4859402fa18e00bc38890c2805f00bc862800920c2431c015906b123e20343f784ed1a0a045483f813f038e202c48188b7043642fc85485d70e7a1d0c86084f70992142c77e8534805f002483090c7005641ac48f821b217e20343f784ed1a0a045483f86d30226202c42290a9002a007430a908b0e2a0d0c190812b14dd00ae863800521161c5485480fd0012069c8308fbf031a009638f8a5e801300c48548009010a431484d90c70c1200948458715005603f47df8193005e1b7c48a87c707820d12017c6c5005b0c3483f402b804a422c38a803120d625a42ed96292185009601890a9001202148628609000a41ac139880b12060c1c83f86c5050a430a00fc67d003b007400f802700c9007600e8691185e1af43d18185081d007e00a871f1372007c00e80930042265c44b88c50132024420780270f461bc44d781190c2a0f5c075821c803f106430a801505463aac08081891d8208c40b7817500ae038400e80930042007c3758a71295d007e0498615002a0a8c75581010276045c0c48ec102de05d407080c5003e52dc60892e90822022c0b080b301de51aa00fc0930c2a00541518eab0276045c0b78175054252dc342828903d100760168073005a00ac00f8027003a024c01294ed005e011c0698bd3295d011e57692fc805f014c012c119002a007c012402d803e00540168119005e0096a188025081500be01689af0232007c013801d0126008400a94ed0ffa3dbc029840d005e185c14e831f008e026412e943d099a01643fd8c0701e101660498021037e11e4219816706fa238a017c01f005a014c206899729da2f4c00e80150ffa024c06a867f0ca2088c0138015013202444b7802e80a7265c00f8093004200543f982a308320a8433f8057010218c4111817e805b568c015c01f002a1a444a89431004b01bc150401f82020ffc00a8027003a024c012801f01aa16b403d802b063e26bc04980151d261ff40298b5501b200b426886710329014e3678079213d00b65aa80d916021342015c02700f616b404980d5135e007401086171d5619fc328802b1412134402980588057024c00a8079213e1ff45aa401f804a1014013801d0126008400f861701c23aac76082e90cfe19440158207144e10646fb8add0b4500ae00f8617003a03840698ec1002a2fe44d78d670126014c0a6828f03d1007e00e801517f2024c00f831e804b00940b0802507fe00546b38027003a024c06a815d0ffa019401589b914a500ae84d844f039e054a012c3ff002a009c00e8093004a588c01581a702f21034047806280570ffc0129623004e024c015840d005a018e2d48149018900b600a801d005a185c18f402d81263b04015840d099e009c00a8091005a038497e8163015a306a016c093004200741ff80252c46289c4cb8934805726bc3f98a19005a1064031802b07da0a3a031c01d002a009c1ff87fd080a1fcc0f1806300d60802031c5df00ca05c2016c01d07fe009401385a9012603540574025880a00540498021096a00943f98a190cfe19446e1821f044207d41504025881a141200ec8a1003a02440498021002a02d40128063005a0284038818081430054070829c805b00740488093005a033c06a402d935e0094050801500c60c946b3801d01321a1401640a18126008400a87b101821292016c01500c6359c05a801d0122026420680270126008436d8a89005a085410c80a1017224d43bf850f296e09740f0819f0a01028600a802500e30304760402d804e007404c801500c6359c05a840d0db6) (q (ReplayFast.packedGroup 6 0x17685e8b0901110166001802700ee000400b9509031e00b2015c07b004b00b41b1802501ca05bc5bf4025818a52cc0154023804a0164011839b2775011e0c68000804b011c58e80230736009202cc047163900960238b1d19da00945944047877e01ea011cb1b004629240238017165e0174063808b017e2c7a023ca49002206a446c808b071a2ca400b805d035e1e6c3ea8b1e8047008c597804700222ca2023c1870f72298a011d39900462ca4126957b0049008e58d9399002e1c9c046804715aa0094676838d00460312023cb1b2732005c0238059017e2f02023c39312ae254c007805c804b00942e08cbb0102029c0234025818a005c596852f00060092032c099012e14bc03740578052000c06a807e801f06bc3c784970afe003a028c07504262872016c0c50057005c0158a5b2732025a015c02500d2170416f8a49012e024c50e402580ae01a2007c00f026a349a007d3b311a61fd4122800f026e3202000c009000100460138c7b0b3e01d464f859b00561a041c683a5018a022c008802500f207b4034802d0a5a019c39085210085004600b8011092a01c403480650a5a1c7c033402b993e1d4c39587310e5a1ddc63d859f00ea166c21b87a5277603140158eab00a20d24043938b0109021e15f81a111b6004a022c0e900b500ae9cd90bd033602ba004c077001200ac6a280770012009c0229173018a11648b7402b80ee00241ef8045004e00ac27484e324a62bf48ba924d0142021c03b800907be033404e9248814301dc00493fd07f2424a022c027000a011492780170d5a26e2022c0050e3e0a5c00b806701420f340228b9f2a1e2e9c65d808b1dd20b7c4688b2d1092035c52082a5073652f45a640a1800a1c7c037409f8d0a1dac03d409b97be005a027c07b079a01fa017c02f009d01fe017807e809700bc025403d805e00f204cc02f01a5025e0178098807f00bc01f4093805e052a008c02f0021024601780c0811300bc05c4085805e02ca040c02f013d01ee017808880df00bc083405b805e0212023c02f07750116017807a808300bc070403985a20a54283402b94d6002200fc21300e900260038027005e011c01c4007800203f400080070012007c02080bb0055010606284471b4d00ae07f805a803f001c3568001081a00bc00f93990e3e033c0798080803f1c7c03d4009a48a45bc20692370c46039a003c027248e00bc0154001a01a03140009009008a404422382090176402a000c0412022001c0209011003e404c80784ef0082404400485c107be1cf40378fb714e624144368903119216344ff81d30066000418a8fe1102a0c2c7fb406f808240444cd8008800f001c00f4041818a1164806400f8afe4ecc46989110fea234442488dd092e1e441d88c3306ee06bc0ec8727190602f43a586c502d20344020800e80cb000c04883bf002a071c034802d072a0e3c03780650322019c296806881230b8400bc02f002d015e0f68075092a0092029c02f012d00b60168017114200b400b80530a56269c5ad4053805a005c045858300c20ce402991dd0fea217c1e18a4b0f31014e296802d002e292c061402d811604e42c18061067200b4050879d0a5a218c290852b0fee477404d81ed0126015c1b08042805b1a8403a806100a60044048802c80a7022c09c8583002a0ce43ce88630a561fdc8ee81d703da024c12b805280af1a8404581390b06018419c80a10f3a218c29087f723ba075c06181ed0086014c02b86f90e76121c05188c10f56024a050c075002a0244aa490a30622419204dc08b0272160c03091dd013650940f680648083036c020409b949e2cfc09c94228133000c0654037806e4142046c187016101ce07b8062809b0e3405a4023892206f2001c35900e600a4177828b051a0a0c0c38099004e05bc1fa81c105464e9c0aa8315009a02b4acd82250136000c06c940f168a21e445d852901a5000e0018001144a030c0114073805201cc10a825504a609240048089015602841f7954b0132069c1518315144a2ac406c4073813233349e281a705460a842b0830d0c62105418a86291d55009e013800880b736f44cc401d81860312004c01f00e6002400e808d016e031404b8075002a29cc01285b90185002602d801f00e6023400e80150cba0f7c0228075018a550400480b703d6030c0f6801700ae01ac0458687047615f448387172485016e00f80eb003a00540b7805b07be011407e803b2a1e037202dc01f011a007405280eb177e016a075c0eb002a1c7c00e805a81d703ac3f9801501da333400e907b003a3acc05940ed802a2ec2075c015020503760b880ca81a30ed406e80d081cb094c1af8099270901b6017806d011201b403a80e50ee207940fe821303e23c3c08e808f0a12282404240e580da01d40fe946d009501b61d180748017002c6084021804201b203fc00b00fd0386005820e8163002c058404b8016012a06fc02104390356010812881a7002c67340cf8016044201fc00b007d033601081b88187002c0e7401180160042060c00b0dfd02ee005848c8173002c6f440b7801606d205ac02102bd02ce00581468153002c0544079801601e2030c00b00c102be0108228809b002c02640ad80420562055c00b05b102960058aac8147002c11540a180161bc204fc00b13e9025e0058cb480b7) (ReplayFast.packedGroup 5 0x906a600041e6800880030024000800306c6019c129806b06aa14a4038815d034a148c0214003800211ec0054001800600240068001000a30f4a028009000209ec13e800d000a001c1e283c7042a085c3b787710022008c0158013005252bc23580df0a3600640184007801200340008005143a022c1cd8315001e0044010800680230b7c00b400f801e0e4c5a6400d82ea00060048353002e002400083c70ee20f1410c821718da287418f82df003650f40a894af0042003402b851b003a2a12000c009074a000400883572809004600483a500021c7ca02400180820002003c011000e14bc3334011804a0022000c009071a0e6c1d1808b08f60004007c01712e225d45a68b9f001e297a004c0030012001400a801f002d0026013803b001211ec0328011005a001c18a806f005e024492787451449002600482a2804700e4011403180e6008a000c0010af100ae5208022805308940114021869a008a00fc00101910076158802280330ad40114013851a008a006c2d50045001e0238032800309bc003800108320004137829f0026005402a8311026609fc1a4835906b60d4c03d8017012e01bc01f804b051a0a2cab8801110760244488852d00b613ec0b084fd012a1a7c010806101160314299804d001a347c5a340138002004c00a8019209a1d844058903003d00660098001007a3f6c211880b12060d4c000801d2002413c1058421208e410427b804480270074009806d006a09c440687ef002a007400c8029242e457c7d992ce8053181c00a8019006a09c440388ed00520124388808322a500a603e818d2ce6434a00cc03d018a005400c811f01f2017c714401f803a000401b904d1fba38bc801401d803a00041b8401d803e007403d80291c82023a00ec01f04de0004151835b003a0a7c196827f06720bac037807b0096025c01f8327051a004441c809110ba14b402d8be707d6022c015884d2cde2cfa00fc01f003a00041378ddd05460a7c1a98015060e0a3430d802b2c0e14148ac805a80570bf4031810505663554a64401f803e0d4c03d401f803e061c015401f803a01ec636804e803b0c0c137800785460006001805900ee00041ef801d27320d4c0298031000d007623d807700d2027c003400180b200b40008cbb27320d4c028871f1436005c0138d4501c6007429780a8800301640008299003e009c04d805d2491000603b800100771c7c04f40318e3e00c401d85b9174d016602c835900b2005c1a980152a1201a45f68bde80d300b400b835b081a012c03780450a4e16ec5ab82e10085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37346 : (runProg 6 (evenMask 217) (s37346,get4 s37346 0) p37346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h84 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z6815 u116 116),(R u1 Z3 1)⟩,⟨Z719,Z4857,(R Z7611 u122 122),Z719⟩,⟨(R u100 Z1797 100),Z5700,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2542 49),(R Z6224 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3665,(R Z6968 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z934,Z5009,Z7746,Z934⟩,⟨(R Z2027 u104 104),Z5831,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6416,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z375,Z3817,Z7103,Z375⟩,⟨Z1287,Z5174,Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z5992,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6544 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4546,Z7246,(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5398 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2365,Z6106,Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R Z6664 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,Z6837,(R u65 Z26 65)⟩,⟨(R u79 Z748 79),Z4886,(R Z7636 u104 104),(R u79 Z748 79)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u49 Z2596 49),Z6260,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3696,(R Z6989 u116 116),(R u1 Z206 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5035,(R Z7780 u104 104),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2083,Z5848,Z2083,Z2083⟩,⟨Z2859,Z6450,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7120,(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5319 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u44 Z2246 44),(R Z6026 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6574 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z612,Z4682,Z7344,Z612⟩,⟨Z1536,(R (R Z5414 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2393,Z6139,Z2393,Z2393⟩,⟨(R u127 Z3291 127),(R Z6703 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z6871 u116 116),(R u1 Z44 1)⟩,⟨(R u15 Z765 15),(R Z4912 u102 102),(R Z7667 u104 104),(R u15 Z765 15)⟩,⟨Z1923,(R Z5798 u102 102),Z1923,Z1923⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6292 u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3739,(R Z7018 u104 104),(R Z268 u22 22)⟩,⟨Z1075,(R (R Z5077 u22 22) u86 86),(R (R Z7830 u104 104) u116 116),Z1075⟩,⟨Z2122,Z5865,Z2122,Z2122⟩,⟨Z2912,Z6486,Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),Z4030,(R Z7144 u122 122),(R Z483 u26 26)⟩,⟨Z1413,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨Z2305,Z6052,Z2305,Z2305⟩,⟨Z3190,(R Z6599 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),Z4745,Z7445,(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),(R Z5477 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2454,(R Z6167 u122 122),Z2454,Z2454⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z6894 u104 104),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4951 u22 22) u86 86),(R Z7709 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1940,(R Z5815 u102 102),Z1940,Z1940⟩,⟨Z2756,Z6334,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3767,Z7066,(R u15 Z320 15)⟩,⟨(R u24 Z1202 24),Z5136,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2146,Z5958,Z2146,Z2146⟩,⟨(R Z2988 u26 26),(R Z6522 u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4282 u22 22) u86 86),(R (R Z7171 u116 116) u122 122),(R u90 Z504 90)⟩,⟨(R u84 Z1438 84),(R (R Z5372 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2349,Z6079,Z2349,Z2349⟩,⟨Z3227,(R Z6628 u122 122),Z3227,Z3227⟩⟩,⟨⟨Z703,(R (R Z4794 u22 22) u86 86),Z7578,Z703⟩,⟨(R Z1733 u36 36),Z5596,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2524 49),Z6199,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,Z6752,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z6819,(R u1 Z7 1)⟩,⟨Z723,(R Z4873 u102 102),(R (R Z7617 u104 104) u122 122),Z723⟩,⟨Z1808,(R Z5723 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6230 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3672,Z6974,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z948 84),(R Z5022 u102 102),(R Z7752 u104 104),(R u84 Z948 84)⟩,⟨Z2034,Z5836,Z2034,Z2034⟩,⟨(R u63 Z2824 63),Z6426,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3830,Z7107,(R Z401 u104 104)⟩,⟨(R u90 Z1319 90),Z5179,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6003 u104 104),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3073,Z6556,Z3073,Z3073⟩⟩,⟨⟨Z573,(R Z4602 u102 102),(R Z7269 u116 116),Z573⟩,⟨Z1497,(R (R Z5402 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2369,Z6112,Z2369,Z2369⟩,⟨(R u127 Z3263 127),(R Z6670 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z6842,(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4892,(R Z7642 u122 122),(R u79 Z752 79)⟩,⟨Z1893,Z5749,Z1893,Z1893⟩,⟨(R u113 Z2632 113),(R Z6268 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R Z6994 u104 104),(R u65 Z225 65)⟩,⟨(R Z1044 u22 22),Z5040,(R Z7799 u104 104),(R Z1044 u22 22)⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨Z2871,Z6460,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R Z7125 u116 116),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5323 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u44 Z2254 44),Z6031,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3140 63),Z6579,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4704,(R Z7352 u122 122),(R Z616 u108 108)⟩,⟨(R u90 Z1545 90),Z5432,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2398 u102 102),Z6146,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3295 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z6879,(R u65 Z64 65)⟩,⟨(R u79 Z785 79),(R (R Z4937 u22 22) u86 86),(R (R Z7672 u104 104) u122 122),(R u79 Z785 79)⟩,⟨Z1928,(R Z5803 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2718 49),Z6308,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3746,(R Z7024 u116 116),(R Z273 u22 22)⟩,⟨(R u24 Z1133 24),(R (R Z5082 u22 22) u86 86),(R Z7842 u122 122),(R u24 Z1133 24)⟩,⟨Z2133,Z5870,Z2133,Z2133⟩,⟨(R u49 Z2932 49),(R Z6492 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z488 90),Z4046,Z7150,(R u90 Z488 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5359 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2326,Z6060,Z2326,Z2326⟩,⟨Z3197,Z6607,Z3197,Z3197⟩⟩,⟨⟨Z676,(R (R Z4752 u22 22) u86 86),(R Z7461 u104 104),Z676⟩,⟨Z1655,Z5487,Z1655,Z1655⟩,⟨(R (R Z2501 u104 104) u108 108),Z6174,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3351,(R Z6730 u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z6906,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4960,(R Z7716 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,Z5819,Z1944,Z1944⟩,⟨(R Z2775 u22 22),Z6342,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,Z7071,(R u79 Z335 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),Z5147,(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u44 Z2150 44),Z5963,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,Z6528,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4300 u22 22) u86 86),Z7223,(R u15 Z513 15)⟩,⟨Z1452,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨Z2353,(R Z6090 u116 116),Z2353,Z2353⟩,⟨(R u63 Z3239 63),(R Z6640 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,(R (R Z4798 u22 22) u86 86),(R Z7585 u116 116),Z707⟩,⟨Z1737,Z5607,Z1737,Z1737⟩,⟨(R u113 Z2528 113),Z6204,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3413,Z6783,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z6827,(R u1 Z15 1)⟩,⟨(R u15 Z734 15),Z4878,(R Z7627 u116 116),(R u15 Z734 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5730,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2550 49),Z6236,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3683,Z6980,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z952 84),(R Z5026 u102 102),(R Z7758 u122 122),(R u84 Z952 84)⟩,⟨Z2044,Z5840,Z2044,Z2044⟩,⟨(R u127 Z2840 127),(R Z6438 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3847,(R Z7111 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1326 90),Z5188,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z6015,Z2230,Z2230⟩,⟨(R u44 Z3085 44),Z6562,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z582,Z4630,(R (R Z7275 u104 104) u116 116),Z582⟩,⟨Z1504,(R (R Z5406 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2377,Z6126,Z2377,Z2377⟩,⟨(R u63 Z3267 63),(R Z6692 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z6856 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4898,Z7648,(R u79 Z757 79)⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,(R Z7000 u122 122),(R u65 Z233 65)⟩,⟨Z1063,Z5045,(R Z7812 u116 116),Z1063⟩,⟨Z2108,Z5857,Z2108,Z2108⟩,⟨(R u24 Z2878 24),(R Z6468 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z455,Z3886,(R Z7130 u104 104),Z455⟩,⟨Z1389,(R (R Z5341 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6036,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z6588,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4731,(R Z7370 u104 104),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5441,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6156,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),Z6713,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z6883 u122 122),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z7686 u116 116) u122 122),(R u79 Z789 79)⟩,⟨Z1932,(R Z5807 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3758,(R (R Z7035 u116 116) u122 122),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5086 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2137 44),Z5879,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2956 113),Z6498,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4116,(R (R Z7155 u104 104) u116 116),(R u90 Z495 90)⟩,⟨(R u84 Z1429 84),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨Z3212,(R Z6618 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z690,(R (R Z4784 u22 22) u86 86),(R Z7472 u104 104),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5495,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6186,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3357,Z6737,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z6921,(R u65 Z126 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4964,Z7728,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1978,Z5823,Z1978,Z1978⟩,⟨(R Z2779 u22 22),Z6402,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3797,(R Z7079 u116 116),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z5161 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z5970,Z2154,Z2154⟩,⟨(R u63 Z3036 63),Z6534,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4305 u22 22) u86 86),(R Z7235 u116 116),(R u15 Z531 15)⟩,⟨Z1464,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1464,Z1464⟩,⟨Z2357,Z6095,Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z6647 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,Z4809,Z7593,Z711⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z6210,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R Z6790 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z6832 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z744 79),Z4882,(R (R Z7631 u116 116) u122 122),(R u79 Z744 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5737,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2577 113),Z6248,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3690,Z6984,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1004 84),Z5031,(R Z7768 u122 122),(R u84 Z1004 84)⟩,⟨(R Z2051 u36 36),Z5844,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6445 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,Z7116,(R u1 Z420 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2240 u108 108),(R Z6020 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6567 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z594,Z4646,(R (R Z7291 u116 116) u122 122),Z594⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5410 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2384,Z6132,Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z6698 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z6865 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R (R Z4905 u22 22) u86 86),(R Z7660 u104 104),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5794 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2669 u20 20),Z6286,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z244,Z3732,Z7012,Z244⟩,⟨(R Z1070 u86 86),Z5052,(R Z7821 u104 104),(R Z1070 u86 86)⟩,⟨Z2113,Z5861,Z2113,Z2113⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6480,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z472,(R Z4014 u102 102),Z7135,Z472⟩,⟨Z1394,(R (R Z5348 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6043,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6594,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4738,(R Z7397 u122 122),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5457,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6162,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z6889,Z88⟩,⟨(R u79 Z793 79),(R (R Z4947 u22 22) u86 86),(R Z7694 u116 116),(R u79 Z793 79)⟩,⟨Z1936,(R Z5811 u102 102),Z1936,Z1936⟩,⟨(R u113 Z2744 113),(R Z6323 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3762,(R Z7046 u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,Z5116,Z1181,Z1181⟩,⟨Z2141,Z5938,Z2141,Z2141⟩,⟨Z2968,Z6510,Z2968,Z2968⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4270 u22 22) u86 86),(R Z7162 u122 122),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5368 u22 22) u86 86),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨Z3223,Z6623,Z3223,Z3223⟩⟩,⟨⟨Z695,(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z7486 u116 116),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z6194,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,Z6744,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,(R Z6943 u116 116),(R Z163 u36 36)⟩,⟨(R (R Z889 u22 22) u26 26),Z5001,(R Z7732 u122 122),(R (R Z889 u22 22) u26 26)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨(R Z2801 u86 86),Z6411,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u24 Z365 24),Z3811,Z7097,(R u24 Z365 24)⟩,⟨(R u90 Z1265 90),Z5166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2169,Z5984,Z2169,Z2169⟩,⟨(R u127 Z3050 127),Z6539,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4518 u102 102),(R Z7241 u104 104),(R u79 Z545 79)⟩,⟨Z1471,(R (R Z5394 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2361,(R Z6100 u122 122),Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z6659,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,Z4836,(R Z7598 u104 104),Z715⟩,⟨(R Z1787 u36 36),Z5661,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2537 113),Z6219,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z6807,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,Z6816,(R u1 Z4 1)⟩,⟨Z720,(R Z4868 u102 102),(R Z7612 u104 104),Z720⟩,⟨(R u100 Z1798 100),Z5701,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2543 49),Z6226,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3666,(R Z6970 u122 122),(R u84 Z173 84)⟩,⟨(R Z939 u20 20),Z5010,(R Z7748 u104 104),(R Z939 u20 20)⟩,⟨(R Z2028 u104 104),Z5832,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,Z6419,Z2806,Z2806⟩⟩,⟨⟨Z380,Z3823,(R Z7104 u116 116),Z380⟩,⟨(R u90 Z1315 90),Z5175,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5994,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3062 127),Z6547,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4594 u102 102),(R Z7247 u122 122),(R u79 Z557 79)⟩,⟨Z1494,(R (R Z5399 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2366,Z6108,Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z6666,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R Z6838 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z749 79),Z4889,Z7637,(R u79 Z749 79)⟩,⟨Z1885,Z5743,Z1885,Z1885⟩,⟨(R u49 Z2597 49),Z6262,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3697,Z6990,(R u1 Z211 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5036,(R (R Z7781 u104 104) u122 122),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨Z2860,Z6454,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R Z7121 u104 104),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5320 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 Z2248 44),(R Z6027 u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6575 u104 104),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z613 u108 108),Z4685,Z7347,(R Z613 u108 108)⟩,⟨(R u90 Z1538 90),(R (R Z5415 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2395 u102 102),Z6140,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3292 127),(R Z6704 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z6872,(R u1 Z45 1)⟩,⟨(R u15 Z766 15),Z4917,(R Z7669 u104 104),(R u15 Z766 15)⟩,⟨Z1925,(R Z5800 u102 102),Z1925,Z1925⟩,⟨Z2700,Z6298,Z2700,Z2700⟩⟩,⟨⟨(R Z270 u22 22),Z3741,(R (R Z7019 u104 104) u116 116),(R Z270 u22 22)⟩,⟨Z1129,(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R (R Z7831 u104 104) u116 116) u122 122),Z1129⟩,⟨Z2125,Z5867,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6488,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4034,(R Z7145 u104 104),(R Z484 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5355 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2317,Z6054,Z2317,Z2317⟩,⟨Z3194,(R Z6600 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4747,(R Z7446 u104 104),(R u79 Z659 79)⟩,⟨Z1629,Z5481,Z1629,Z1629⟩,⟨(R u44 Z2465 44),(R Z6168 u122 122),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3326,Z6727,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z6898 u116 116),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4953,(R Z7712 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R Z5816 u102 102),Z1941,Z1941⟩,⟨Z2761,Z6336,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R Z7067 u122 122),(R u79 Z328 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z5137,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u44 Z2147 44),Z5959,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2989 u26 26),(R Z6523 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4292 u22 22) u86 86),(R Z7172 u122 122),(R u90 Z505 90)⟩,⟨Z1439,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨Z2350,Z6080,Z2350,Z2350⟩,⟨(R Z3228 u122 122),(R Z6631 u104 104),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z704,(R (R Z4795 u22 22) u86 86),(R Z7581 u104 104),Z704⟩,⟨(R Z1734 u36 36),(R Z5599 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2525 113),Z6200,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,Z6768,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z6821,(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4874 u102 102),(R Z7620 u116 116),(R u15 Z726 15)⟩,⟨Z1817,Z5725,Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6231 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3679,(R Z6975 u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z949 84),(R Z5023 u102 102),(R (R Z7753 u104 104) u122 122),(R u84 Z949 84)⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6428,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3842,Z7108,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1320 90),Z5183,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2189,(R Z6004 u104 104),Z2189,Z2189⟩,⟨(R u44 Z3074 44),(R Z6558 u116 116),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z579,(R Z4606 u102 102),(R Z7271 u122 122),Z579⟩,⟨Z1499,(R (R Z5403 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2370,Z6120,Z2370,Z2370⟩,⟨Z3264,(R Z6671 u122 122),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,Z6844,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4893,Z7644,(R u79 Z753 79)⟩,⟨Z1894,Z5750,Z1894,Z1894⟩,⟨(R u113 Z2633 113),Z6270,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,Z6997,(R u65 Z226 65)⟩,⟨(R Z1045 u22 22),Z5042,(R (R Z7800 u104 104) u116 116),(R Z1045 u22 22)⟩,⟨Z2104,Z5854,Z2104,Z2104⟩,⟨(R u24 Z2872 24),Z6464,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,Z7126,(R u65 Z449 65)⟩,⟨Z1366,(R (R Z5324 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u44 Z2255 44),Z6032,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3151 127),Z6580,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4710,(R Z7355 u104 104),(R Z617 u108 108)⟩,⟨(R Z1550 u86 86),(R Z5434 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2399 u102 102),Z6147,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3296 127),(R Z6710 u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z6880 u122 122),(R u65 Z65 65)⟩,⟨(R u79 Z786 79),(R (R Z4939 u22 22) u86 86),(R Z7677 u122 122),(R u79 Z786 79)⟩,⟨Z1929,(R Z5804 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2719 49),Z6310,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3747,(R Z7031 u116 116),Z275⟩,⟨(R u24 Z1136 24),(R (R Z5083 u22 22) u86 86),(R Z7849 u116 116),(R u24 Z1136 24)⟩,⟨Z2134,Z5871,Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z6494,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z489,(R (R Z4058 u22 22) u86 86),(R Z7151 u122 122),Z489⟩,⟨(R u90 Z1423 90),(R (R Z5360 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2327,Z6062,Z2327,Z2327⟩,⟨Z3200,Z6608,Z3200,Z3200⟩⟩,⟨⟨Z683,Z4757,Z7466,Z683⟩,⟨(R Z1656 u88 88),Z5491,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6176,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3352,Z6731,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R Z6910 u104 104),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4961,(R (R Z7717 u104 104) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1947,Z5820,Z1947,Z1947⟩,⟨(R Z2776 u22 22),Z6344,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3793,Z7072,(R u79 Z340 79)⟩,⟨Z1235,(R Z5158 u102 102),Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z5964,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3024 63),(R Z6530 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4302 u22 22) u86 86),(R Z7226 u122 122),(R u15 Z517 15)⟩,⟨Z1454,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1454,Z1454⟩,⟨Z2354,(R Z6091 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R (R Z6642 u104 104) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4800,Z7586,Z708⟩,⟨(R u100 Z1752 100),(R Z5623 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2529 113),(R Z6206 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3415,Z6785,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z6828 u122 122),(R u1 Z18 1)⟩,⟨(R u15 Z741 15),Z4879,Z7628,(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5731,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u49 Z2551 49),Z6242,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3684,(R Z6981 u122 122),(R u84 Z184 84)⟩,⟨Z969,(R Z5027 u102 102),(R Z7765 u122 122),Z969⟩,⟨Z2045,Z5841,Z2045,Z2045⟩,⟨(R u127 Z2841 127),(R Z6440 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3848,Z7112,Z406⟩,⟨(R u90 Z1328 90),Z5189,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2236 u108 108),Z6016,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z6563,Z3086,Z3086⟩⟩,⟨⟨(R u44 Z585 44),Z4634,(R Z7276 u104 104),(R u44 Z585 44)⟩,⟨Z1510,(R (R Z5407 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2378,Z6128,Z2378,Z2378⟩,⟨(R u63 Z3268 63),Z6694,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R Z6860 u116 116),(R u1 Z37 1)⟩,⟨Z758,Z4899,Z7650,Z758⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R Z2645 u116 116),(R Z6282 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3727,(R Z7002 u104 104),(R u65 Z237 65)⟩,⟨Z1064,Z5047,(R (R Z7816 u116 116) u122 122),Z1064⟩,⟨Z2109,Z5858,Z2109,Z2109⟩,⟨Z2880,Z6470,Z2880,Z2880⟩⟩,⟨⟨Z459,Z3978,Z7131,Z459⟩,⟨Z1390,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1390,Z1390⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6038,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3162 127),(R Z6590 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4733,(R (R Z7380 u104 104) u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5442,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),Z6714,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3598,Z6884,(R u65 Z69 65)⟩,⟨(R u79 Z790 79),(R (R Z4944 u22 22) u86 86),(R Z7687 u122 122),(R u79 Z790 79)⟩,⟨Z1933,(R Z5808 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3759,(R Z7036 u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5087 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2138 44),Z5886,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2958 113),Z6500,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,(R (R Z4253 u22 22) u86 86),(R Z7156 u104 104),Z496⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5365 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2339,Z6067,Z2339,Z2339⟩,⟨Z3213,(R Z6619 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z691,(R (R Z4786 u22 22) u86 86),(R (R Z7473 u104 104) u122 122),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z6188,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6738,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R Z6925 u104 104),(R u65 Z128 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4982 u102 102),(R Z7729 u122 122),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨Z2781,Z6404,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),Z3799,Z7080,(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z5163 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,Z5972,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4306 u22 22) u86 86),Z7236,(R u79 Z539 79)⟩,⟨Z1465,(R (R Z5390 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2358,Z6096,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z6648 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z712,Z4811,(R Z7594 u116 116),Z712⟩,⟨Z1782,Z5648,Z1782,Z1782⟩,⟨(R u113 Z2533 113),Z6211,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z6791,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z6833,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),Z4883,(R Z7632 u122 122),(R u79 Z745 79)⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R (R Z2593 u116 116) u122 122),Z6250,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨Z194,Z3691,(R Z6985 u104 104),Z194⟩,⟨(R u84 Z1010 84),Z5032,(R Z7773 u116 116),(R u84 Z1010 84)⟩,⟨(R Z2052 u36 36),Z5845,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6446 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3866,(R Z7117 u122 122),(R u1 Z421 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6568 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z602,Z4658,(R Z7292 u122 122),Z602⟩,⟨(R u90 Z1527 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2386,Z6134,Z2386,Z2386⟩,⟨(R u63 Z3272 63),(R Z6699 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z6866 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R u15 Z762 15),Z4908,(R Z7664 u116 116),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5795 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6288,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z247,Z3733,(R Z7013 u116 116),Z247⟩,⟨(R Z1071 u86 86),Z5054,(R (R Z7827 u104 104) u116 116),(R Z1071 u86 86)⟩,⟨Z2115,Z5862,Z2115,Z2115⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6482 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z480 u26 26),Z4018,(R Z7136 u122 122),(R Z480 u26 26)⟩,⟨Z1400,(R (R Z5349 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6044,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3166 127),Z6595,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4740,(R Z7422 u122 122),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6163,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z6721,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,Z6890,(R u1 Z89 1)⟩,⟨(R u79 Z794 79),(R (R Z4948 u22 22) u86 86),(R Z7696 u122 122),(R u79 Z794 79)⟩,⟨Z1937,(R Z5812 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R Z6324 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R Z7052 u122 122),(R u15 Z305 15)⟩,⟨(R u24 Z1190 24),Z5125,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2142,Z5947,Z2142,Z2142⟩,⟨Z2977,Z6512,Z2977,Z2977⟩⟩,⟨⟨Z500,(R (R Z4271 u22 22) u86 86),Z7168,Z500⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5369 u22 22) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2345,(R Z6075 u104 104),Z2345,Z2345⟩,⟨(R Z3224 u122 122),Z6624,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z696,(R (R Z4791 u22 22) u86 86),(R (R Z7487 u116 116) u122 122),Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5503,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z6195,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z6745 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3649,Z6944,(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5003 u102 102),(R Z7741 u104 104),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2019,Z5828,Z2019,Z2019⟩,⟨(R (R Z2802 u86 86) u102 102),Z6412,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z3813,Z7099,Z366⟩,⟨(R u90 Z1267 90),Z5167,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u127 Z3051 127),Z6540,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u102 102),Z7242,(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5395 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2362,Z6102,Z2362,Z2362⟩,⟨(R u127 Z3255 127),Z6660,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,Z4852,(R Z7604 u122 122),Z716⟩,⟨(R Z1788 u36 36),Z5683,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2538 113),Z6220,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z6811 u104 104),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z6817 u122 122),(R u1 Z5 1)⟩,⟨Z721,(R Z4870 u102 102),(R Z7614 u104 104),Z721⟩,⟨(R u100 Z1799 100),Z5704,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2544 49),Z6227,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3670,Z6971,(R u84 Z175 84)⟩,⟨(R Z940 u20 20),Z5011,(R Z7750 u104 104),(R Z940 u20 20)⟩,⟨Z2032,Z5833,Z2032,Z2032⟩,⟨(R u63 Z2808 63),(R Z6423 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z390,Z3826,Z7105,Z390⟩,⟨(R u90 Z1316 90),Z5177,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5996,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3063 127),Z6548,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R Z4596 u102 102),(R Z7250 u104 104),Z562⟩,⟨Z1495,(R (R Z5400 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2367,Z6110,Z2367,Z2367⟩,⟨(R u127 Z3260 127),Z6667,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,Z6840,(R u65 Z28 65)⟩,⟨(R u79 Z750 79),Z4890,Z7639,(R u79 Z750 79)⟩,⟨Z1886,Z5747,Z1886,Z1886⟩,⟨(R u49 Z2598 49),Z6264,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R Z6991 u122 122),(R u1 Z213 1)⟩,⟨Z1023,Z5038,(R Z7794 u116 116),Z1023⟩,⟨Z2089,Z5850,Z2089,Z2089⟩,⟨(R u24 Z2863 24),Z6455,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7122,(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5321 u22 22) u86 86),Z1362,Z1362⟩,⟨(R u44 Z2249 44),(R Z6028 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3127 63),(R Z6576 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4686,Z7349,(R Z614 u108 108)⟩,⟨(R u90 Z1539 90),(R (R Z5416 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2396 u102 102),(R Z6143 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R Z6873 u122 122),(R u65 Z62 65)⟩,⟨(R u15 Z767 15),Z4919,(R (R Z7670 u104 104) u116 116),(R u15 Z767 15)⟩,⟨Z1926,(R Z5801 u102 102),Z1926,Z1926⟩,⟨(R u49 Z2706 49),Z6302,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3742,(R Z7020 u104 104),(R Z271 u22 22)⟩,⟨(R u24 Z1130 24),(R (R Z5080 u22 22) u86 86),(R (R Z7832 u104 104) u122 122),(R u24 Z1130 24)⟩,⟨Z2130,Z5868,Z2130,Z2130⟩,⟨(R u49 Z2921 49),(R Z6490 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4037,Z7148,(R Z485 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5356 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨Z3195,(R Z6603 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4748,(R Z7450 u116 116),(R u79 Z660 79)⟩,⟨(R Z1653 u88 88),Z5483,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2478,Z6170,Z2478,Z2478⟩,⟨Z3327,(R Z6728 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6899,(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4955,(R Z7714 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z5817,Z1942,Z1942⟩,⟨Z2767,(R Z6338 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z331 79),Z3771,Z7069,(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5144,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u44 Z2148 44),Z5960,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2990 u26 26),(R Z6524 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z507,(R (R Z4294 u22 22) u86 86),Z7219,Z507⟩,⟨(R u84 Z1440 84),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R Z3229 u122 122),(R Z6632 u104 104),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z705,(R (R Z4796 u22 22) u86 86),Z7582,Z705⟩,⟨(R Z1735 u36 36),Z5604,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2526 113),Z6202,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z6777,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z6822 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4876,Z7621,(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),Z5726,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2548 49),(R Z6232 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3680,Z6978,(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R Z5024 u102 102),Z7755,(R u84 Z950 84)⟩,⟨Z2039,Z5838,Z2039,Z2039⟩,⟨(R u127 Z2834 127),Z6434,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3843,Z7109,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5185,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2191 44),Z6007,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3082,(R Z6559 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u44 Z580 44),(R Z4617 u102 102),(R Z7272 u104 104),(R u44 Z580 44)⟩,⟨Z1500,(R (R Z5404 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2374,Z6122,Z2374,Z2374⟩,⟨(R u63 Z3265 63),(R Z6672 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,Z6846,(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4894,(R Z7645 u104 104),(R u79 Z754 79)⟩,⟨Z1896,Z5752,Z1896,Z1896⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R Z6998 u116 116),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),Z5043,(R Z7801 u104 104),(R Z1046 u22 22)⟩,⟨Z2105,Z5855,Z2105,Z2105⟩,⟨(R u24 Z2875 24),(R Z6466 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,(R Z7127 u122 122),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5325 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u44 Z2258 44),Z6034,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3152 127),Z6586,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4715,(R Z7361 u122 122),Z618⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R Z2400 u102 102),Z6148,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3297 127),(R Z6711 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R Z6881 u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z787 79),(R (R Z4940 u22 22) u86 86),(R Z7684 u122 122),(R u79 Z787 79)⟩,⟨Z1930,(R Z5805 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2727 113),Z6311,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3749,Z7032,Z284⟩,⟨Z1155,(R (R Z5084 u22 22) u86 86),(R Z7851 u122 122),Z1155⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6495,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4060 u22 22) u86 86),(R Z7152 u104 104),(R u90 Z491 90)⟩,⟨(R u84 Z1425 84),(R (R Z5361 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2328,Z6063,Z2328,Z2328⟩,⟨Z3201,Z6614,Z3201,Z3201⟩⟩,⟨⟨Z688,Z4762,(R Z7470 u104 104),Z688⟩,⟨(R Z1657 u88 88),Z5493,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2503 u108 108),Z6182,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3353,Z6735,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R Z6914 u116 116),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4962,(R Z7720 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1950,Z5821,Z1950,Z1950⟩,⟨(R Z2777 u22 22),(R Z6346 u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,Z7074,(R u79 Z341 79)⟩,⟨Z1247,(R Z5159 u102 102),Z1247,Z1247⟩,⟨(R u44 Z2152 44),Z5966,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3025 63),(R Z6531 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4303 u22 22) u86 86),Z7227,(R u15 Z518 15)⟩,⟨Z1455,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1455,Z1455⟩,⟨Z2355,(R Z6092 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R (R Z6643 u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,Z4806,(R Z7587 u122 122),Z709⟩,⟨(R u100 Z1753 100),Z5630,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2530 113),(R Z6207 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z6786 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z6829,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),Z4880,(R Z7629 u122 122),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5732,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2573 113),Z6244,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3688,Z6982,(R u100 Z185 100)⟩,⟨(R u84 Z998 84),(R Z5028 u102 102),(R Z7766 u116 116),(R u84 Z998 84)⟩,⟨Z2046,Z5842,Z2046,Z2046⟩,⟨(R u127 Z2846 127),Z6442,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,Z7114,(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),Z5191,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2237 u108 108),(R Z6018 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6564,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z586,Z4636,(R (R Z7277 u104 104) u122 122),Z586⟩,⟨Z1516,(R (R Z5408 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2380,Z6130,Z2380,Z2380⟩,⟨(R u63 Z3269 63),Z6695,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,Z6861,(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4901,(R Z7651 u122 122),(R u15 Z759 15)⟩,⟨Z1913,(R Z5792 u102 102),Z1913,Z1913⟩,⟨Z2652,(R Z6283 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z238 65),Z3729,(R Z7006 u116 116),(R u65 Z238 65)⟩,⟨Z1065,Z5049,(R Z7819 u104 104),Z1065⟩,⟨Z2110,Z5859,Z2110,Z2110⟩,⟨(R (R Z2906 u104 104) u116 116),Z6472,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z460,(R (R Z3986 u22 22) u86 86),Z7133,Z460⟩,⟨Z1392,(R (R Z5345 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u44 Z2265 44),Z6040,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3163 127),(R Z6591 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4735 u22 22) u86 86),(R Z7381 u104 104),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5447,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z6716,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,Z6886,(R u65 Z70 65)⟩,⟨(R u79 Z791 79),(R (R Z4945 u22 22) u86 86),(R Z7690 u104 104),(R u79 Z791 79)⟩,⟨Z1934,(R Z5809 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2738 113),Z6318,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3760,Z7041,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),Z5098,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2139 44),Z5887,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2961 u122 122),Z6504,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4254 u22 22) u86 86),(R (R Z7157 u104 104) u122 122),(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),(R (R Z5366 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3217,(R Z6620 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z693,(R (R Z4787 u22 22) u86 86),Z7477,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6190,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3373,(R Z6741 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z6929 u116 116),(R u65 Z130 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4987,(R Z7730 u116 116),(R (R Z887 u20 20) u22 22)⟩,⟨Z2002,Z5825,Z2002,Z2002⟩,⟨Z2790,Z6406,Z2790,Z2790⟩⟩,⟨⟨Z349,Z3800,(R Z7081 u122 122),Z349⟩,⟨(R u90 Z1262 90),(R Z5164 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z6536,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4307 u22 22) u86 86),(R Z7237 u122 122),(R u79 Z543 79)⟩,⟨Z1466,(R (R Z5392 u22 22) u86 86),Z1466,Z1466⟩,⟨Z2359,(R Z6098 u122 122),Z2359,Z2359⟩,⟨(R u127 Z3252 127),(R (R Z6651 u104 104) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z713,Z4827,Z7595,Z713⟩,⟨Z1783,Z5656,Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6212,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z6792 u122 122),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,Z6835,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),Z4884,Z7633,(R u79 Z746 79)⟩,⟨Z1873,Z5739,Z1873,Z1873⟩,⟨Z2594,Z6254,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3692,Z6986,(R u1 Z200 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5033,(R Z7778 u104 104),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R Z2055 u36 36),Z5846,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6447 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,Z7118,(R u1 Z424 1)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 Z2243 44),Z6023,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6571,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z603,Z4665,(R Z7300 u104 104),Z603⟩,⟨(R u90 Z1532 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2387,Z6135,Z2387,Z2387⟩,⟨(R u63 Z3273 63),(R Z6700 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z6867 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4909,Z7665,(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6290 u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z249,Z3735,Z7014,Z249⟩,⟨(R Z1072 u86 86),(R (R Z5073 u22 22) u86 86),(R Z7828 u104 104),(R Z1072 u86 86)⟩,⟨Z2116,Z5863,Z2116,Z2116⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6483 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z481,Z4022,Z7137,Z481⟩,⟨Z1401,(R (R Z5350 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3177,Z6596,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),(R Z4742 u102 102),(R Z7427 u104 104),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5460,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6164,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,Z6723,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z6891,(R u1 Z91 1)⟩,⟨Z810,(R (R Z4949 u22 22) u86 86),(R Z7698 u104 104),Z810⟩,⟨Z1938,(R Z5813 u102 102),Z1938,Z1938⟩,⟨Z2753,Z6326,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3764,Z7057,(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),Z5131,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2144,Z5955,Z2144,Z2144⟩,⟨Z2986,Z6518,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4272 u22 22) u86 86),(R Z7169 u122 122),(R u90 Z501 90)⟩,⟨(R u90 Z1436 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2347,(R Z6076 u104 104),Z2347,Z2347⟩,⟨(R Z3225 u122 122),(R Z6626 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z697,(R (R Z4792 u22 22) u86 86),(R Z7488 u122 122),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5504,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z6196,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6746,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3661,Z6960,(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5006,Z7744,(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2024 u104 104),Z5829,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6414,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u24 Z369 24),Z3814,(R Z7100 u104 104),(R u24 Z369 24)⟩,⟨(R u90 Z1268 90),Z5170,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,Z5990,Z2180,Z2180⟩,⟨(R u127 Z3056 127),(R Z6542 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4522,Z7244,(R u79 Z551 79)⟩,⟨Z1479,(R (R Z5396 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2363,Z6103,Z2363,Z2363⟩,⟨(R u127 Z3256 127),(R Z6662 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,Z4853,(R Z7605 u104 104),Z717⟩,⟨(R Z1789 u36 36),Z5692,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6222 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,Z6812,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z6818,(R u1 Z6 1)⟩,⟨Z722,(R Z4872 u102 102),(R (R Z7615 u104 104) u116 116),Z722⟩,⟨(R u100 Z1800 100),Z5707,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2545 49),Z6228,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3671,Z6972,(R u100 Z176 100)⟩,⟨(R Z941 u20 20),(R Z5021 u102 102),(R (R Z7751 u104 104) u116 116),(R Z941 u20 20)⟩,⟨Z2033,Z5835,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R Z6424 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3829,(R Z7106 u122 122),(R Z400 u88 88)⟩,⟨(R u90 Z1317 90),Z5178,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z6000,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3071,Z6555,Z3071,Z3071⟩⟩,⟨⟨Z565,(R Z4598 u102 102),(R Z7258 u104 104),Z565⟩,⟨Z1496,(R (R Z5401 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2368,Z6111,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6668,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z6841 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4891,(R Z7640 u116 116),(R u79 Z751 79)⟩,⟨Z1892,Z5748,Z1892,Z1892⟩,⟨(R u49 Z2610 49),(R Z6266 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z6993,(R u65 Z221 65)⟩,⟨Z1037,Z5039,(R Z7796 u122 122),Z1037⟩,⟨Z2095,Z5851,Z2095,Z2095⟩,⟨Z2870,Z6456,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7124,(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5322 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u44 Z2252 44),Z6030,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),Z6578,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4694,Z7351,(R Z615 u108 108)⟩,⟨Z1542,(R (R Z5417 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2397,(R Z6144 u104 104),Z2397,Z2397⟩,⟨(R u127 Z3294 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3587,(R Z6878 u116 116),(R u65 Z63 65)⟩,⟨(R u15 Z768 15),Z4920,(R Z7671 u104 104),(R u15 Z768 15)⟩,⟨Z1927,(R Z5802 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2707 49),Z6306,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3745,(R (R Z7021 u104 104) u122 122),(R Z272 u22 22)⟩,⟨(R u24 Z1132 24),(R (R Z5081 u22 22) u86 86),(R Z7839 u122 122),(R u24 Z1132 24)⟩,⟨Z2131,Z5869,Z2131,Z2131⟩,⟨(R u49 Z2930 49),(R Z6491 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z486,Z4039,(R Z7149 u116 116),Z486⟩,⟨(R u90 Z1421 90),(R (R Z5358 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2319,Z6059,Z2319,Z2319⟩,⟨Z3196,(R Z6604 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z671,Z4749,Z7451,Z671⟩,⟨(R Z1654 u88 88),Z5486,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2496,Z6172,Z2496,Z2496⟩,⟨Z3328,Z6729,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z6900 u122 122),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4957 u102 102),(R (R Z7715 u104 104) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1943,Z5818,Z1943,Z1943⟩,⟨Z2774,(R Z6340 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z334 79),Z3773,Z7070,(R u79 Z334 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z5146,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u44 Z2149 44),Z5962,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2991 u26 26),Z6526,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z512,(R (R Z4298 u22 22) u86 86),(R Z7220 u104 104),Z512⟩,⟨Z1447,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u63 Z3235 63),(R Z6639 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R (R Z4797 u22 22) u86 86),Z7584,Z706⟩,⟨(R Z1736 u36 36),Z5605,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2527 113),Z6203,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z6782,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z6825,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z4877,(R Z7622 u122 122),(R u15 Z732 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5727,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2549 49),Z6234,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3682,(R Z6979 u116 116),(R u100 Z182 100)⟩,⟨(R u84 Z951 84),(R Z5025 u102 102),Z7757,(R u84 Z951 84)⟩,⟨Z2040,Z5839,Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z6436,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3845,Z7110,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1325 90),Z5186,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R u44 Z3083 44),(R Z6560 u116 116),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4620 u102 102),(R Z7274 u104 104),(R u44 Z581 44)⟩,⟨Z1503,(R (R Z5405 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2375,Z6124,Z2375,Z2375⟩,⟨(R u63 Z3266 63),(R Z6691 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3555,(R Z6847 u122 122),Z35⟩,⟨(R u79 Z755 79),Z4895,Z7646,(R u79 Z755 79)⟩,⟨Z1897,(R Z5789 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2635 113),Z6278,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,Z6999,(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z5044,(R Z7805 u116 116),(R Z1048 u22 22)⟩,⟨Z2107,Z5856,Z2107,Z2107⟩,⟨(R u24 Z2877 24),(R Z6467 u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7129,(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5326 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u44 Z2261 44),Z6035,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),Z6587,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4721,(R Z7363 u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5440,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z6155,Z2401,Z2401⟩,⟨(R u127 Z3298 127),(R Z6712 u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R (R Z6882 u116 116) u122 122),(R u65 Z67 65)⟩,⟨(R u79 Z788 79),(R (R Z4941 u22 22) u86 86),(R Z7685 u116 116),(R u79 Z788 79)⟩,⟨Z1931,(R Z5806 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2731 113),Z6312,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,(R Z7034 u116 116),(R Z294 u86 86)⟩,⟨Z1168,(R (R Z5085 u22 22) u86 86),(R (R Z7852 u116 116) u122 122),Z1168⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z6496,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,Z4078,(R Z7154 u104 104),Z492⟩,⟨(R u84 Z1428 84),(R (R Z5362 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨Z3211,Z6616,Z3211,Z3211⟩⟩,⟨⟨Z689,Z4764,(R (R Z7471 u104 104) u116 116),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),Z6184,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3355,Z6736,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R Z6916 u122 122),(R u65 Z118 65)⟩,⟨Z864,Z4963,(R Z7727 u116 116),Z864⟩,⟨Z1977,Z5822,Z1977,Z1977⟩,⟨(R Z2778 u22 22),(R Z6348 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3795,(R Z7075 u104 104),(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),(R Z5160 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2153,Z5968,Z2153,Z2153⟩,⟨(R u63 Z3031 63),(R Z6532 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4304 u22 22) u86 86),(R Z7231 u104 104),(R u15 Z519 15)⟩,⟨Z1456,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1456,Z1456⟩,⟨Z2356,Z6094,Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4807,(R Z7590 u104 104),Z710⟩,⟨(R Z1763 u102 102),Z5636,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2531 113),(R Z6208 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z6789,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6831,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),Z4881,(R Z7630 u116 116),(R u79 Z743 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5735,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2574 113),Z6246,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3689,Z6983,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z999 84),Z5030,(R (R Z7767 u116 116) u122 122),(R u84 Z999 84)⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨(R u127 Z2847 127),Z6444,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R Z7115 u116 116),(R u1 Z415 1)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5192,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2238 u108 108),(R Z6019 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6566 u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z593,Z4642,(R Z7290 u116 116),Z593⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5409 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2381,Z6131,Z2381,Z2381⟩,⟨(R u63 Z3270 63),Z6696,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R Z6862 u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4902,(R Z7653 u104 104),(R u15 Z760 15)⟩,⟨Z1917,(R Z5793 u102 102),Z1917,Z1917⟩,⟨(R Z2668 u36 36),(R Z6284 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3730,(R Z7009 u104 104),(R u65 Z239 65)⟩,⟨Z1069,Z5051,(R (R Z7820 u104 104) u116 116),Z1069⟩,⟨Z2112,Z5860,Z2112,Z2112⟩,⟨(R (R Z2907 u88 88) u116 116),Z6478,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z470,(R (R Z3988 u22 22) u86 86),(R Z7134 u116 116),Z470⟩,⟨Z1393,(R (R Z5346 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6042,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6592 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4736,(R Z7395 u116 116),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5453,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,Z6888,(R u65 Z71 65)⟩,⟨(R u79 Z792 79),(R (R Z4946 u22 22) u86 86),Z7693,(R u79 Z792 79)⟩,⟨Z1935,(R Z5810 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2743 113),(R Z6322 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3761,Z7042,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),Z5101,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),Z5919,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2966,(R Z6507 u104 104),Z2966,Z2966⟩⟩,⟨⟨Z498,(R (R Z4255 u22 22) u86 86),Z7161,Z498⟩,⟨(R u90 Z1433 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2343,Z6071,Z2343,Z2343⟩,⟨Z3218,Z6622,Z3218,Z3218⟩⟩,⟨⟨Z694,(R (R Z4788 u22 22) u86 86),Z7484,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6192,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,Z6742,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z6939 u104 104),Z141⟩,⟨(R (R Z888 u20 20) u26 26),Z4991,(R (R Z7731 u116 116) u122 122),(R (R Z888 u20 20) u26 26)⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨(R Z2800 u102 102),Z6410,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z353,Z3810,Z7096,Z353⟩,⟨(R u90 Z1264 90),Z5165,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2167,Z5980,Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z6538,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4308 u22 22) u86 86),Z7239,(R u79 Z544 79)⟩,⟨Z1470,(R (R Z5393 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2360,(R Z6099 u122 122),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R (R Z6652 u104 104) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4835,(R Z7596 u122 122),Z714⟩,⟨(R Z1786 u36 36),Z5659,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2536 113),Z6218,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z6806,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R Z6836 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),Z4885,Z7635,(R u79 Z747 79)⟩,⟨Z1874,Z5740,Z1874,Z1874⟩,⟨(R u49 Z2595 49),Z6256,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3694,Z6988,(R u1 Z201 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5034,(R (R Z7779 u104 104) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R Z2056 u36 36),Z5847,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2855,(R Z6448 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7119,(R u1 Z426 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 Z2245 44),Z6024,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6572,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z605,Z4678,(R Z7331 u122 122),Z605⟩,⟨(R u90 Z1533 90),(R (R Z5413 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z6702 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R (R Z6868 u104 104) u122 122),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),Z4910,(R Z7666 u122 122),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6291 u122 122),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z262,Z3737,(R Z7016 u104 104),Z262⟩,⟨(R Z1074 u86 86),(R (R Z5076 u22 22) u86 86),(R (R Z7829 u104 104) u122 122),(R Z1074 u86 86)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6484 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z482 u26 26),Z4024,(R Z7142 u116 116),(R Z482 u26 26)⟩,⟨Z1404,(R (R Z5352 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2300,Z6051,Z2300,Z2300⟩,⟨Z3182,(R Z6598 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4743,(R Z7437 u104 104),(R u79 Z657 79)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6166 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6724 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z6893,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4950 u22 22) u86 86),(R Z7702 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1939,(R Z5814 u102 102),Z1939,Z1939⟩,⟨Z2755,Z6328,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R Z7065 u116 116),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z5134,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨(R Z2987 u26 26),Z6520,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7170 u116 116),(R u90 Z502 90)⟩,⟨(R u84 Z1437 84),(R (R Z5371 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R Z3226 u122 122),(R Z6627 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z702,(R (R Z4793 u22 22) u86 86),(R Z7577 u122 122),Z702⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨(R u49 Z2519 49),Z6198,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3392,(R Z6747 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3663,(R Z6964 u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨Z917,Z5008,(R Z7745 u116 116),Z917⟩,⟨(R Z2025 u104 104),Z5830,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6415,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3816,Z7101,(R u24 Z372 24)⟩,⟨Z1280,Z5172,Z1280,Z1280⟩,⟨(R (R Z2183 u108 108) u122 122),Z5991,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3057 127),(R Z6543 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4538,(R Z7245 u116 116),(R u79 Z555 79)⟩,⟨Z1481,(R (R Z5397 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2364,Z6104,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z6663 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,Z4855,(R Z7609 u116 116),Z718⟩,⟨(R u100 Z1796 100),Z5694,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2541,(R Z6223 u116 116),Z2541,Z2541⟩,⟨Z3463,Z6814,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37346 ok37346)
