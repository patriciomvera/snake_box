import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 319523) (lf 688174) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 105015709040696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389332) (lf 8117396146029278461990) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 131955757547606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16577650839) (lf 1099000919389798492) (lf 16577650839) (lf 16577650839)) (node (lf 70926889558109) (lf 111057654333508) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 29139004497941) (lf 9150341751067296202780) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 115461539381256) (lf 64325255864357) (lf 64325255864357)) (node (lf 778331) (lf 7748299120674179547148) (lf 778331) (lf 778331)) (lf 3277077)) (node (node (lf 14698111115) (lf 927833887852838952) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 12818284580) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255266859) (lf 81368558567444) (lf 8255266859) (lf 8255266859)) (lf 3293515))) (node (node (node (lf 1335431) (lf 11544059948) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 12080283700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714383) (lf 14965850172) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 93463186473002) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 8043483061248158040088) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 1008923970718318668) (lf 7449468967) (lf 7449468967)) (node (lf 67626072694811) (lf 990873288056143880) (lf 67626072694811) (lf 67626072694811)) (lf 115457138689183988937637950)) (node (node (lf 702645114753925252) (lf 10469670940) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134152566751380) (lf 860288693293219852) (lf 134152566751380) (lf 134152566751380)) (node (lf 843877) (lf 9002812825677532119052) (lf 843877) (lf 843877)) (lf 3473695)) (node (node (lf 86322065875085) (lf 6862999537914772619308) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 860280998456541222) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980418733) (lf 91264028819492) (lf 16980418733) (lf 16980418733)) (lf 3473751))) (node (node (node (lf 4630683653) (lf 688195) (lf 4630683653) (lf 4630683653)) (node (lf 2751782921) (lf 8265123228703135580212) (lf 2751782921) (lf 2751782921)) (node (lf 63227757748243) (lf 122609640030276) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440295481) (lf 1098976173398753330) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956871) (lf 8043591147639215128600) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 9298167939321234718810) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 91266444738568) (lf 68725987057755) (lf 68725987057755)) (lf 2105473)) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 1099000914021089292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 990868890010042380) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 221207) (lf 11543347244) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 1098983323579875366) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 1098976173398310948) (lf 16040943823) (lf 16040943823)) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 6346364587667236257808) (lf 22541666230281) (lf 22541666230281)) (node (lf 12349415590) (lf 136351925076026) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158293) (lf 1004418179181199434) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8117513249515194957880) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422740499) (lf 1134990677303197720) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 14965571592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 111055641018376) (lf 68725718556701) (lf 68725718556701)) (lf 3285391)) (node (node (lf 10805780629) (lf 837761894768394280) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 1004413777510744084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 7047274567) (lf 747678906567671828) (lf 7047274567) (lf 7047274567)) (lf 3277117)) (node (node (lf 1826959) (lf 8265069181109560524844) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 105015306321970) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846332147) (lf 120952453627940) (lf 16846332147) (lf 16846332147)) (lf 3342709)))) (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 16107044910) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1004413779926663224) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187076642734132) (lf 945847186716393510) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624500363) (lf 117657408552976) (lf 13624500363) (lf 13624500363)) (node (lf 4094009387) (lf 136354475212896) (lf 4094009387) (lf 4094009387)) (node (lf 2040023) (lf 76968229961736) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658288700) (lf 120953259130948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980732527781374738436) (lf 8264916049926136627228) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325524299797) (lf 12818645000) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827035) (lf 828739301008506892) (lf 1827035) (lf 1827035)) (lf 3408153)) (node (node (lf 51129237069845) (lf 1134999473396285480) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 12818366500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056427) (lf 945837291111743508) (lf 2056427) (lf 2056427)) (lf 3457359))) (node (node (node (lf 1335443) (lf 1597486) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 131953475846196) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695889) (lf 122609640030268) (lf 1695889) (lf 1695889)) (node (lf 7986667575) (lf 990885382684442666) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 92369177608216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583686701) (lf 1135030259721961548) (lf 7583686701) (lf 7583686701)) (node (lf 121510733439179) (lf 93461307228168) (lf 121510733439179) (lf 121510733439179)) (lf 2105567)) (node (node (lf 810733705035423876) (lf 85767544733724) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 30239992635415) (lf 105012756250636) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 8117396131735627300876) (lf 942187) (lf 942187)) (lf 3195173)) (node (node (lf 121506840682645) (lf 810742496564248620) (lf 121506840682645) (lf 121506840682645)) (node (lf 33538661785629) (lf 1004403883113906214) (lf 33538661785629) (lf 33538661785629)) (node (lf 138554573144236) (lf 93462515236900) (lf 138554573144236) (lf 138554573144236)) (lf 3440987))) (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 12214435894) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 14966128708) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872496543863466164280) (lf 1098979471933276216) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927820697673220230) (lf 819738700702728216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319405306755432466) (lf 105014769737770) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398294557) (lf 990885382684229640) (lf 51133398294557) (lf 51133398294557)) (lf 8658034801)) (node (node (lf 7896026202252887867526) (lf 92364614254632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 860280997248581652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 9003001976861882023948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 1319063) (lf 119858310889516) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 105014769516586) (lf 614467) (lf 614467)) (node (lf 7584211049) (lf 990893079265738788) (lf 7584211049) (lf 7584211049)) (lf 3211625))) (node (node (node (lf 9740061028098951421958) (lf 6641584550441164013584) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1507497) (lf 15033172044) (lf 1507497) (lf 1507497)) (node (lf 64327135043605) (lf 122609103339594) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 1098979471933636664) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 981868287690965016) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 105015306240008) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218715) (lf 134148203773960) (lf 139103322218715) (lf 139103322218715)) (lf 3350935)) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 105013293416468) (lf 101717107875993) (lf 101717107875993)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 2214830097) (lf 8265123224305089069100) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 105015306403890) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577880243) (lf 134148203790372) (lf 16577880243) (lf 16577880243)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087473688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1008926169741606958) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495245658989821964) (lf 1004423675531460664) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 139104933028021) (lf 8117477210822571278374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 80999653353768227677749252) (lf 136349106503696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 113255335444556) (lf 3020201997) (lf 3020201997)) (node (lf 1843353) (lf 909804095508938760) (lf 1843353) (lf 1843353)) (node (lf 16980599005) (lf 990907372917112902) (lf 16980599005) (lf 16980599005))) (node (node (lf 86321931657363) (lf 85767544487964) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568007182266614972436) (lf 860268902083624972) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1585337444088922204) (lf 909804095509135372) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375389)) (node (node (lf 51129237020685) (lf 9298167911833444024360) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 115461539381284) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943787) (lf 1098959680724058132) (lf 16040943787) (lf 16040943787)) (lf 3227987))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 1035920284480454790) (lf 981883680853688372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1843345) (lf 14966128700) (lf 1843345) (lf 1843345)) (node (lf 16577880279) (lf 909824986230259762) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 8043555118842196099096) (lf 3154255887) (lf 3154255887)) (node (lf 3020234769) (lf 8265123242996786741326) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956933029675210) (lf 4563697672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415)) (node (node (lf 3691192343) (lf 1134992876326453276) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 1004413776973873164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 76970512056332) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 8117288054694580748428) (lf 6863008545114027376684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658617006051033448476) (lf 122606687125542) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7584211051) (lf 945849385739436068) (lf 7584211051) (lf 7584211051)) (lf 3375457))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 131953610063926) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 122609103093830) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 990893079265837112) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143082815497) (lf 10201235480) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816485367955) (lf 122609103093823) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555767885) (lf 101159633616904) (lf 53332555767885) (lf 53332555767885)) (lf 17249050865)) (node (node (lf 31337759285257) (lf 810740297540993064) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136309) (lf 860288693830090772) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258149) (lf 81367887282196) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 1269911) (lf 138550008840236) (lf 1269911) (lf 1269911)) (node (lf 55531042086981) (lf 1004413778987139114) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990771) (lf 4698112036) (lf 1990771) (lf 1990771)) (lf 3539307))) (node (node (node (lf 2885804043) (lf 756683907872915472) (lf 2885804043) (lf 2885804043)) (node (lf 90067113590792198824411146) (lf 13825114190) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 1004423677276291154) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 120952453644348) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 9150566928849641881624) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299827) (lf 12818284552) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553499295962) (lf 990907372917112840) (lf 138553499295962) (lf 138553499295962)) (lf 3293449)) (node (node (lf 85232590957988797898440714) (lf 123156577386536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136901614182553) (lf 105014500835364) (lf 136901614182553) (lf 136901614182553)) (node (lf 66528037642341) (lf 828743699323617300) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 6509830161) (lf 837768490630152238) (lf 6509830161) (lf 6509830161)) (node (lf 58829040082955) (lf 990896933328093234) (lf 58829040082955) (lf 58829040082955)) (node (lf 9224480056519836713138) (lf 120953259130916) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 102266661453876) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339945998) (lf 1099000916973879352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863540) (lf 828755794488393770) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86321394720907) (lf 9298140877041540218896) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611226252) (lf 123151745450060) (lf 11611226252) (lf 11611226252)) (node (lf 51133398278219) (lf 828743699054886920) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 990907373722501202) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99516339658901) (lf 8264952078723155656732) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 860278797688422412) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585337444088922144) (lf 6789149493632830849036) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522845)) (node (node (lf 85837127537679366701088780) (lf 810742494416715820) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998078618) (lf 12818645028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980467885) (lf 990873288862040084) (lf 16980467885) (lf 16980467885)) (lf 3424597))) (node (node (node (lf 1409392645) (lf 1597516) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 981883680853753908) (lf 2751782949) (lf 2751782949)) (node (lf 50033618231379) (lf 14965850180) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 1098976173398458418) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239495) (lf 10200924184) (lf 3154239495) (lf 3154239495)) (node (lf 1369119578441187344) (lf 1135026961187029076) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 9224371956382669815962) (lf 6979616776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615)) (node (node (lf 10268893331) (lf 1134992876326518812) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 1004423672578670604) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 945832893065232396) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 990879889489035404) (lf 8264961094718503436332) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 1004413778718703654) (lf 1564735) (lf 1564735)) (node (lf 7449731119) (lf 828760191729549348) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (node (lf 7046897705) (lf 12482936890) (lf 7046897705) (lf 7046897705)) (node (lf 64327672045651) (lf 122610311200838) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 101162049650744) (lf 16712114361) (lf 16712114361))) (node (node (lf 87970662170764) (lf 136349643374616) (lf 87970662170764) (lf 87970662170764)) (node (lf 6863008549520194945170) (lf 122604941836296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555702301) (lf 1098979471933243400) (lf 53332555702301) (lf 53332555702301)) (lf 1157563659344281824)) (node (node (lf 10330428900450345598984) (lf 100066832859176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638497305) (lf 105013293121556) (lf 31339638497305) (lf 31339638497305)) (node (lf 2007269) (lf 990873288056274964) (lf 2007269) (lf 2007269)) (lf 3277113)) (node (node (lf 1237135) (lf 1008900880974053420) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1098983323848310826) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332435) (lf 6979813412) (lf 8255332435) (lf 8255332435)) (lf 3178869))) (node (node (node (lf 9597722763) (lf 94567664025616) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 15033172052) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248672278) (lf 1099000918718709842) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 1098999263142838332) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 92369446043676) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286629) (lf 12818366472) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553297944732) (lf 666609713080860684) (lf 138553297944732) (lf 138553297944732)) (lf 3244301)) (node (node (lf 14698127515) (lf 92364614500392) (lf 14698127515) (lf 14698127515)) (node (lf 9150418326558640242840) (lf 105015306240036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 13282196226605860028456) (lf 8117396136133673811988) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3342663)) (node (node (lf 10805780625) (lf 12214255662) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233316286277107722) (lf 1098983324385181746) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 801731997163995174) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 352291) (lf 14362001454) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 122607895085112) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676557187077582389300) (lf 828753597881057318) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 9664299024) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 123159932829786) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951382) (lf 134153237332072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 990907372917112900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46731190542357) (lf 9297915703657241051164) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 122609640030216) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 8117234002149041668108) (lf 778327) (lf 778327)) (lf 3293461)) (node (node (lf 14698373275) (lf 981877083783987240) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487963) (lf 14965768228) (lf 33539064487963) (lf 33539064487963)) (node (lf 7181262891) (lf 990873288056471572) (lf 7181262891) (lf 7181262891)) (lf 3391821))) (node (node (node (lf 1597575) (lf 13087637548) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 111063492804668) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 909820588183748650) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 8264843990133075312664) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943849737030778894) (lf 1135024762163740748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626072629275) (lf 81370839941128) (lf 67626072629275) (lf 67626072629275)) (lf 2105595)) (node (node (lf 810733705035423890) (lf 123155772080156) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134152768102548) (lf 1004403881369075724) (lf 134152768102548) (lf 134152768102548)) (node (lf 942181) (lf 828739301277106188) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 121506572230805) (lf 98967589650476) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 860285396503117862) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554573144292) (lf 990883183660941348) (lf 138554573144292) (lf 138554573144292)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 1597524) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 9298140896832749518900) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020456222141603906) (lf 120959097602116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926621122665) (lf 101159633649720) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 8264952076524132401176) (lf 13892722831) (lf 13892722831)) (node (lf 63225878470707) (lf 122605479125012) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 828755793682972680) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577)) (node (node (lf 12282159239) (lf 837761893560336424) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 105013292859412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 8117513225325939146764) (lf 1925283) (lf 1925283)) (lf 3244337)) (node (node (lf 188431) (lf 113261241024556) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 1099000915765919782) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 101159096746020) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 83572547584016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384614) (lf 138550948364346) (lf 1384614) (lf 1384614)) (node (lf 64327672045637) (lf 990902981514461258) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 9002956965054864048184) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570224147) (lf 927825091759816728) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 105014500835336) (lf 1482805) (lf 1482805)) (node (lf 68725718491165) (lf 115454224400392) (lf 68725718491165) (lf 68725718491165)) (lf 3293443)) (node (node (lf 12416393365) (lf 837761895305265192) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 945860935041040404) (lf 101717107974313) (lf 101717107974313)) (node (lf 7047274535) (lf 7748380189865518874644) (lf 7047274535) (lf 7047274535)) (lf 3326269)) (node (node (lf 8191210140627507527822) (lf 1008900880974118956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 122607492366386) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443662547) (lf 6979878948) (lf 16443662547) (lf 16443662547)) (lf 3252619)))) (node (node (node (node (lf 155655) (lf 9664225296) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 16643981358) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 945860937456959544) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 91266444984358) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 119856431841296) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 138553498501216) (lf 3020251149) (lf 3020251149)) (node (lf 1761433) (lf 828739301008310280) (lf 1761433) (lf 1761433)) (node (lf 14020102025499227422780) (lf 1098999263142838340) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 83418980840614172431630340) (lf 837755296490569756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 14966128648) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827031) (lf 76969840771084) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 33537319477269) (lf 9298122875837170237480) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 14965850148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925323) (lf 990873288056537108) (lf 1925323) (lf 1925323)) (lf 3490127))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 136351522422836) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079631) (lf 120959097602108) (lf 16175079631) (lf 16175079631)) (node (lf 16712130803) (lf 828760191998033970) (lf 16712130803) (lf 16712130803))) (node (node (lf 774704907479523466) (lf 94568200896536) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3154452497) (lf 1135043453861691468) (lf 3154452497) (lf 3154452497)) (node (lf 138003542139091) (lf 97859890610184) (lf 138003542139091) (lf 138003542139091)) (lf 2105535)) (node (node (lf 1237015) (lf 963856087936237596) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 122604942295052) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 828739304229896204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227941)) (node (node (lf 121506840682637) (lf 7896017206044386557996) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 105014501015590) (lf 68723570810925) (lf 68723570810925)) (node (lf 138554170441900) (lf 93463052107812) (lf 138554170441900) (lf 138554170441900)) (lf 3539291))) (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 12214501430) (lf 3825541157) (lf 3825541157)) (node (lf 133605092909203) (lf 134153237332036) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417144) (lf 101159767932984) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 14965833791) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605901) (lf 990889780730806280) (lf 68725718605901) (lf 68725718605901)) (lf 8658034785)) (node (node (lf 1253401) (lf 6715425583125804515368) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1004396185324437524) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 765693303332306964) (lf 1876069) (lf 1876069)) (lf 3326259)) (node (node (lf 1319055) (lf 123156845821996) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 122606955561002) (lf 680003) (lf 680003)) (node (lf 1657395039200723048) (lf 101162049536036) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309929))) (node (node (node (lf 9740061028098951421956) (lf 6862945479326081286160) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 16107044940) (lf 1400875) (lf 1400875)) (node (lf 12544200348022960848916) (lf 1098989372571549770) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980599027) (lf 120952453627964) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 1008889885857841176) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864371) (lf 122607492284424) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977949) (lf 120952453644296) (lf 123709890977949) (lf 123709890977949)) (lf 3178761)) (node (node (lf 3959660571) (lf 11274977320) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297257) (lf 122605479460884) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577781927) (lf 801722101559345172) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 6509830173) (lf 9298140892434703007788) (lf 6509830173) (lf 6509830173)) (node (lf 43435877294091) (lf 122607492448306) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846315731) (lf 990902974870536228) (lf 16846315731) (lf 16846315731)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1135026961187029038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 105015709335608) (lf 1695823) (lf 1695823)) (node (lf 136905641205941) (lf 9002956955159259398182) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 81000833945388945089052676) (lf 138548129792016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094009357) (lf 981897974504865868) (lf 4094009357) (lf 4094009357)) (node (lf 2039961) (lf 990868890009567240) (lf 2039961) (lf 2039961)) (node (lf 17249050869) (lf 1098999263142838342) (lf 17249050869) (lf 17249050869))) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 1004384090159480844) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1585320401457348640) (lf 990868890009763852) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391773)) (node (node (lf 51131384569877) (lf 9150666016837537234984) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260044443) (lf 122609640030244) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 8117513229723985657876) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 12483584058) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1008905279020564532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974417) (lf 134153237332028) (lf 1974417) (lf 1974417)) (node (lf 16577880247) (lf 990889780730888242) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 8264916047727113371672) (lf 5301739535) (lf 5301739535)) (node (lf 7583670313) (lf 981902372551442516) (lf 7583670313) (lf 7583670313)) (node (lf 8191345281055680184474) (lf 111055640756232) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383)) (node (node (lf 5838675991) (lf 7896134290838605381660) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 945860934504169484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 990868890009960460) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 990879889489084564) (lf 100067101294636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11658900734477227950124) (lf 105014501097510) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7584211023) (lf 990885382684229668) (lf 7584211023) (lf 7584211023)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 16107044931) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999397) (lf 136351656640566) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970752647314) (lf 115461539381318) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 101162049634360) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 119856968712216) (lf 1140957193) (lf 1140957193)) (node (lf 133603213615283) (lf 122609640030271) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057749) (lf 101159767834632) (lf 68725987057749) (lf 68725987057749)) (lf 17249050849)) (node (node (lf 10330320810210796666888) (lf 7896017203845363302440) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772715033) (lf 1004403881905946644) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564549) (lf 81368424153108) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 1269903) (lf 94563637755948) (lf 1269903) (lf 1269903)) (node (lf 46734412128261) (lf 945860936517435434) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852679251) (lf 111055640952868) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 5033385995) (lf 8264898028930557345808) (lf 5033385995) (lf 5033385995)) (node (lf 90068884532267570048622626) (lf 123159127523406) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 65426781003847) (lf 115461539561554) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 1098989367538040892) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 9298140881439586730008) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 14965768200) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160135155868) (lf 1098993765584617480) (lf 123160135155868) (lf 123160135155868)) (lf 3326217)) (node (node (lf 10537361555) (lf 131952670539816) (lf 10537361555) (lf 10537361555)) (node (lf 833265998702641304) (lf 122606686879780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 13282160193960349040680) (lf 828743699860488212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439)) (node (node (lf 10805813401) (lf 12080021550) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 1004423675128807474) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 1098999263142838308) (lf 2007157) (lf 2007157)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 11274838056) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 837768492375031860) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 12818350140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1117027414004498612) (lf 8117396148228301717546) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154468903) (lf 136347495596108) (lf 3154468903) (lf 3154468903)) (node (lf 67626206978123) (lf 81367887151112) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 9003002015344788996178) (lf 1056887) (lf 1056887))) (node (node (lf 99516071190661) (lf 100066027552796) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 860280996711710732) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843421) (lf 6789167508031340363788) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 819749693805674540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004372998013082) (lf 14966128676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980517093) (lf 9003001981259928535060) (lf 16980517093) (lf 16980517093)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 13825761358) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 1008905279020630068) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757764691) (lf 111063492804676) (lf 63227757764691) (lf 63227757764691)) (node (lf 9150697582724241866934) (lf 1098976173398474802) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723143) (lf 98966247473176) (lf 5301723143) (lf 5301723143)) (node (lf 1369155862459154472) (lf 1135030259721961556) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1810525) (lf 134148203511816) (lf 1810525) (lf 1810525)) (lf 1958111)) (node (node (lf 10268893319) (lf 8265123215508996046876) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 105012756545548) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 990868890010025996) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 270363) (lf 9150404810258172526636) (lf 270363) (lf 270363)) (node (lf 516155) (lf 945860936248999974) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 97860561813540) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 119859250413626) (lf 7046766601) (lf 7046766601)) (node (lf 51132995624981) (lf 12818645062) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 8117477220718175928376) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (node (lf 8929061901273753084066) (lf 105013292728328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 120952453562376) (lf 68725987057693) (lf 68725987057693)) (lf 3162371)) (node (node (lf 10330428900450345582600) (lf 7896026211044618059816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119913) (lf 122605479165972) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892455) (lf 81370840072212) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 1564823) (lf 1116987273641558060) (lf 1564823) (lf 1564823)) (node (lf 97926681115943859833552900) (lf 1099000916034355242) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8255332403) (lf 134148203708452) (lf 8255332403) (lf 8255332403)) (lf 3195253))) (node (node (node (lf 10403029131) (lf 9664053264) (lf 10403029131) (lf 10403029131)) (node (lf 837764100167843978) (lf 16107044948) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12618104422856248573974) (lf 120959097700444) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 134148204068924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 756690504405811228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 14965850120) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553499295900) (lf 6789068428839538032652) (lf 138553499295900) (lf 138553499295900)) (lf 3260685)) (node (node (lf 12550627475) (lf 981877083783921704) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628641944) (lf 122607492284452) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1925227) (lf 828743702276407316) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 15100813457) (lf 12482723886) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 1099000916571226162) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528306044981) (lf 8117369124431514189862) (lf 66528306044981) (lf 66528306044981)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 417827) (lf 14630469678) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 105015709057080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434528969722038816768052) (lf 990883183661121574) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476885643) (lf 113259361976336) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (node (lf 1843415) (lf 134155384815720) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619420) (lf 115455700910148) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46732801155093) (lf 6641602571436743295004) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 120959097602056) (lf 33538661720085) (lf 33538661720085)) (node (lf 778319) (lf 9002677717688710758412) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 1286173) (lf 1008898681950863400) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 12818350116) (lf 33539064422427) (lf 33539064422427)) (node (lf 13355992209000575352874) (lf 81370840268820) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3359055))) (node (node (node (lf 1204363) (lf 376867) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 119858847760436) (lf 100616656707719) (lf 100616656707719)) (node (lf 1843407) (lf 122609103093820) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 93465468174378) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 9297861658262689251352) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485289) (lf 1008926169741606988) (lf 3154485289) (lf 3154485289)) (node (lf 104576584825608357357961242) (lf 1098959680723648520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105591)) (node (node (lf 810731505810817156) (lf 131951865233436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 105012756185100) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 828739301813977100) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 121506572230797) (lf 810742496027377708) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 1004400584578973734) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135039063198040236) (lf 91266444738596) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 14362894422) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 9298167918430513791028) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 122610311200836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306077753) (lf 990893079265771576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 9297969744653746339864) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319406406334308386) (lf 14965792804) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398294605) (lf 93462515236872) (lf 51133398294605) (lf 51133398294605)) (lf 8658067569)) (node (node (lf 14429642887) (lf 11274666024) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 122605478903828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 9002956940865608237068) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 86441664369572614215221262) (lf 11543412780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 860285396771553322) (lf 565315) (lf 565315)) (node (lf 1080995317913796814) (lf 101159633616932) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 6198808649475800924176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12349415590) (lf 688204) (lf 12349415590) (lf 12349415590)) (node (lf 51132995510293) (lf 1004423676739420234) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266907) (lf 990893080071340088) (lf 8255266907) (lf 8255266907))) (node (node (lf 5570256915) (lf 9298086838244058185752) (lf 5570256915) (lf 5570256915)) (node (lf 33538930286643) (lf 122606686879752) (lf 33538930286643) (lf 33538930286643)) (node (lf 105181121531399715726983244) (lf 120952453627912) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3318163)) (node (node (lf 12416458905) (lf 9150422822457658785832) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974297) (lf 1004418175557320724) (lf 101717107974297) (lf 101717107974297)) (node (lf 7986798631) (lf 9002758786880050085908) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 1318945) (lf 1116987273641623596) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 105015306387506) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 134148203773988) (lf 16443662515) (lf 16443662515)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 13087408144) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 16912449582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 51132458639373) (lf 1004418177973239864) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320629) (lf 1098969576328691750) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42332338626571) (lf 123154966773776) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538124898341) (lf 136355548954736) (lf 33538124898341) (lf 33538124898341)) (node (lf 16711868569) (lf 76969840574472) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025498824769596) (lf 134148204068932) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 83418980840616371454885892) (lf 10469359644) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 134153237331976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827023) (lf 76970377641996) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 51129505521677) (lf 8265123222106065813544) (lf 51129505521677) (lf 51129505521677)) (node (lf 102816351084699) (lf 111063492804644) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925291) (lf 81370840334356) (lf 1925291) (lf 1925291)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 138550545711156) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16174932113) (lf 122610311200828) (lf 16174932113) (lf 16174932113)) (node (lf 16712130791) (lf 9002839868166017318962) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 774702703892070424) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686697) (lf 963883575726997582) (lf 7583686697) (lf 7583686697)) (node (lf 121510733439131) (lf 101158828146696) (lf 121510733439131) (lf 121510733439131)) (lf 2056439)) (node (node (lf 1677910035) (lf 981870486714155036) (lf 1677910035) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 105012756267020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 9002839847275296391180) (lf 1892581) (lf 1892581)) (lf 3260709)) (node (node (lf 121506572181645) (lf 8043591158634331406380) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 122606687060006) (lf 68723570810909) (lf 68723570810909)) (node (lf 138554573095084) (lf 93463186325540) (lf 138554573095084) (lf 138554573095084)) (lf 3277149))) (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 117659958689846) (lf 2751766537) (lf 2751766537)) (node (lf 1089990970954113218) (lf 134155384815684) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 909828284765208632) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9346855575561) (lf 837753099212242968) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617462112403) (lf 14965850175) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398229021) (lf 1098976173398310920) (lf 51133398229021) (lf 51133398229021)) (lf 8657969249)) (node (node (lf 13745439023113) (lf 6862999535715749363752) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813353) (lf 860285395295158292) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852597349) (lf 801722100888141844) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 1564833) (lf 131952938975276) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 105014769532970) (lf 1663171) (lf 1663171)) (node (lf 1974511) (lf 1098979471933243428) (lf 1974511) (lf 1974511)) (lf 3342697))) (node (node (node (lf 1138699) (lf 92368640737296) (lf 1138699) (lf 1138699)) (node (lf 32438747488267) (lf 16643981388) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544308438262509879316) (lf 1099000918181838922) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599019) (lf 6979878972) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 1134990677303263256) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 105015708942344) (lf 33538661834789) (lf 33538661834789)) (node (lf 139103053766813) (lf 990902974870536200) (lf 139103053766813) (lf 139103053766813)) (lf 3211529)) (node (node (lf 6107144219) (lf 117659019165736) (lf 6107144219) (lf 6107144219)) (node (lf 101716973658265) (lf 1098983322371915796) (lf 101716973658265) (lf 101716973658265)) (node (lf 135255904018598) (lf 801722102230433812) (lf 135255904018598) (lf 135255904018598)) (lf 3260741)) (node (node (lf 2214797329) (lf 9150593961442522431532) (lf 2214797329) (lf 2214797329)) (node (lf 58829979623499) (lf 1004413779524010034) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846315699) (lf 990907372917112868) (lf 16846315699) (lf 16846315699)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 100067638165556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028197556295) (lf 122607895380024) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 801734196187250730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017446539126980612) (lf 1080943082922934288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 117653516222540) (lf 33538124849165) (lf 33538124849165)) (node (lf 136354475983000) (lf 81366276538376) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249050845) (lf 9002956974950468698186) (lf 17249050845) (lf 17249050845))) (node (node (lf 99516339626131) (lf 810733699934355484) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 105012755988492) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 76972793561100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440925)) (node (node (lf 51131384569869) (lf 9298239969427482083368) (lf 51131384569869) (lf 51131384569869)) (node (lf 855786745484361882) (lf 120959097602084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980517099) (lf 945837292588253204) (lf 16980517099) (lf 16980517099)) (lf 3342675))) (node (node (node (lf 2483101701) (lf 13087752250) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1135006070465986612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429406352) (lf 134155384815676) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577781975) (lf 1098976173398392882) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 9150359763266782461976) (lf 3154239499) (lf 3154239499)) (node (lf 7583670289) (lf 1008926169741606996) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029675162) (lf 115454224138248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663)) (node (node (lf 5838659603) (lf 981870486714220572) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 1004418175020449804) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 76972793757708) (lf 1876131) (lf 1876131)) (lf 3227943)) (node (node (lf 990879889489084556) (lf 819749695282135084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95509714816837451367415836) (lf 122606687141926) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584210991) (lf 93465468026916) (lf 7584210991) (lf 7584210991)) (lf 3440993))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 138550679928886) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 122609640030278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 1098979471933341752) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956877) (lf 123155503644696) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 14966128703) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555767837) (lf 990893079265738760) (lf 53332555767837) (lf 53332555767837)) (lf 17249018097)) (node (node (lf 10330428900450345598996) (lf 8264952085320225423400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136297) (lf 105013293056020) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564517) (lf 81368558370836) (lf 7852564517) (lf 7852564517)) (lf 3506487)) (node (node (lf 1564827) (lf 963864884029259820) (lf 1564827) (lf 1564827)) (node (lf 11953940565911115702338) (lf 990896932791222314) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852679219) (lf 115454224334884) (lf 7852679219) (lf 7852679219)) (lf 3457393))) (node (node (node (lf 5033517067) (lf 8855193839290336739344) (lf 5033517067) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 14362001492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834326425623) (lf 122609640210514) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315707) (lf 990907372917112892) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 9298167903037351002136) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 12818350088) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135030266232520860) (lf 120953259130888) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3457291)) (node (node (lf 10537361547) (lf 136350717116456) (lf 10537361547) (lf 10537361547)) (node (lf 1116994424628740264) (lf 105014769303588) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 13282196222757368004648) (lf 828743699994705940) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591)) (node (node (lf 10805813393) (lf 98961684070446) (lf 10805813393) (lf 10805813393)) (node (lf 58829174300683) (lf 105015306682418) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528306159701) (lf 134148204068900) (lf 66528306159701) (lf 66528306159701)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 94568939110444) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 12080218164) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 14965833788) (lf 16040714443) (lf 16040714443)) (node (lf 1135041812513980596) (lf 828755796904312874) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293049483) (lf 702645109854011416) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154468879) (lf 138546787287116) (lf 3154468879) (lf 3154468879)) (node (lf 67626072694859) (lf 81368424022024) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 1098993765584797778) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 102265050841116) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217918100) (lf 860285394758287372) (lf 101167217918100) (lf 101167217918100)) (node (lf 2105569) (lf 765688906493804556) (lf 2105569) (lf 2105569)) (lf 3408159)) (node (node (lf 85837127663781805736280076) (lf 11543101484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 134153237332004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175112365) (lf 1098959680724336660) (lf 16175112365) (lf 16175112365)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 13826023502) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1135006070466052148) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834460741651) (lf 122609103093828) (lf 47834460741651) (lf 47834460741651)) (node (lf 2039929) (lf 9002920932959310135346) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 810731500911099928) (lf 5301985295) (lf 5301985295)) (node (lf 11216124825265393434640) (lf 8265123247394833252438) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332555817045) (lf 828753594659684360) (lf 53332555817045) (lf 53332555817045)) (lf 1958079)) (node (node (lf 12282175639) (lf 9298140883638609985564) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 122604942589964) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 76972793823244) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 270359) (lf 9297978762848117375020) (lf 270359) (lf 270359)) (node (lf 516151) (lf 1004418176765280294) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 97861232902180) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 91269532598407) (lf 16913031292) (lf 91269532598407) (lf 91269532598407)) (node (lf 57728185999369) (lf 123157785346106) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 134153237332038) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 909828286778523704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422724115) (lf 83568521478168) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 122605478772744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718556749) (lf 6979813384) (lf 68725718556749) (lf 68725718556749)) (lf 3187075)) (node (node (lf 10268893333) (lf 9297978760649094119464) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 105013293137940) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449944167) (lf 1098959680723779604) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 1826967) (lf 1135001672419475500) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 860288695843356722) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 111055641018404) (lf 7718199347) (lf 7718199347)) (lf 3277173))) (node (node (node (lf 11476770955) (lf 98965710602256) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578930204834) (lf 16643981396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16577650899) (lf 122610311299164) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 120952453644356) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 756690504942682140) (lf 1220629) (lf 1220629)) (node (lf 64325524332597) (lf 111063492804616) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826911) (lf 666609714691473420) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 14698111123) (lf 1008898681950797864) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424494424216) (lf 105015708942372) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 7449960523) (lf 9002839851673342902292) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 1008894837687255184) (lf 102260219002926) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173398212802) (lf 105015708975160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528305913909) (lf 828753595465138214) (lf 66528305913909) (lf 66528305913909)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 15033172014) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 122607895101496) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676543674628493180980) (lf 1098969576328626214) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624369291) (lf 9664364560) (lf 13624369291) (lf 13624369291)) (node (lf 3020251173) (lf 131956428636256) (lf 3020251173) (lf 3020251173)) (node (lf 16711950551) (lf 666609712007053320) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619388) (lf 1098993765584617540) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299813) (lf 122610311200776) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843423) (lf 765688905285795852) (lf 1843423) (lf 1843423)) (lf 3375385)) (node (node (lf 33537051025429) (lf 1116985074618368040) (lf 33537051025429) (lf 33537051025429)) (node (lf 67623924949019) (lf 14965833764) (lf 67623924949019) (lf 67623924949019)) (node (lf 1958123) (lf 1098959680723976212) (lf 1958123) (lf 1958123)) (lf 3408207))) (node (node (node (lf 1597579) (lf 1335342) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 123157382692916) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974479) (lf 115461539381308) (lf 1974479) (lf 1974479)) (node (lf 8121147447) (lf 1098971775351881770) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 6641584554839210524696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154485265) (lf 1135026961187029068) (lf 3154485265) (lf 3154485265)) (node (lf 104576584825608357357895706) (lf 91262015537160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105583)) (node (node (lf 810733704834072708) (lf 138548935098396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 122604942229516) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 7453313345080875483148) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 88521223348365) (lf 7600869300864496861228) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 860288695038050342) (lf 68723570860061) (lf 68723570860061)) (node (lf 131957100675244) (lf 828755793682972708) (lf 131957100675244) (lf 131957100675244)) (lf 3391835))) (node (node (node (lf 9933258885) (lf 14631067738) (lf 9933258885) (lf 9933258885)) (node (lf 57728185999399) (lf 102266795671606) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 12818645060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 101162049568824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892706439) (lf 100065759117336) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 105014501302310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605909) (lf 909820588183601160) (lf 68725718605909) (lf 68725718605909)) (lf 8658067553)) (node (node (lf 14429905047) (lf 927833887449923624) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 860278798225293332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 990868890815528972) (lf 1990819) (lf 1990819)) (lf 3227955)) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 105014769451050) (lf 581699) (lf 581699)) (node (lf 1974385) (lf 909828284765110308) (lf 1974385) (lf 1974385)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 85771570872336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12349415590) (lf 14630469708) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045589) (lf 111063493050442) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266875) (lf 9003002001051137835064) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570453523) (lf 963853888913047576) (lf 5570453523) (lf 5570453523)) (node (lf 31339638579237) (lf 105014769303560) (lf 31339638579237) (lf 31339638579237)) (node (lf 105181121517887267174711324) (lf 6979878920) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3326211)) (node (node (lf 828750302635278484) (lf 11274911784) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297269) (lf 1004423673115541524) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 765693304540315668) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 2214830105) (lf 1135001672419541036) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 122607492431922) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880275) (lf 120952453644324) (lf 16577880275) (lf 16577880275)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 10939990040) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608610) (lf 138546787287086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1495245658989871116) (lf 990896933730746424) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 139104664576181) (lf 990883183661203494) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009381) (lf 138554572243056) (lf 4094009381) (lf 4094009381)) (node (lf 2040033) (lf 76970377445384) (lf 2040033) (lf 2040033)) (node (lf 16980599029) (lf 990902974870536262) (lf 16980599029) (lf 16980599029))) (node (node (lf 83418980840616371656237060) (lf 85767007617052) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 134155384815624) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 76970511859724) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 33537050976269) (lf 9150593959243499175976) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 122609103093796) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943819) (lf 1098959680724041748) (lf 16040943819) (lf 16040943819)) (lf 3162451))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999074) (lf 98961684267060) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1974497) (lf 12818645052) (lf 1974497) (lf 1974497)) (node (lf 16712130743) (lf 97861098766386) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907479523460) (lf 774702704428941336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583686673) (lf 8265105228598277226574) (lf 7583686673) (lf 7583686673)) (node (lf 138003407855771) (lf 4026826760) (lf 138003407855771) (lf 138003407855771)) (lf 2056431)) (node (node (lf 1677910023) (lf 1008892084881031196) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855654) (lf 122604942311436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 76970377838604) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 720662262378037388) (lf 8264952087519248678956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570745373) (lf 105014501081126) (lf 68723570745373) (lf 68723570745373)) (node (lf 1957999) (lf 909820588183601188) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 981902380672499858) (lf 111063492804678) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 945857082321043512) (lf 16712130805) (lf 16712130805))) (node (node (lf 1140973577) (lf 10201169944) (lf 1140973577) (lf 1140973577)) (node (lf 133602945179827) (lf 12818571334) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 101159096745992) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772813337) (lf 1004400583371014164) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 828743699055018004) (lf 7047258181) (lf 7047258181)) (lf 3506485)) (node (node (lf 1826977) (lf 136350985551916) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 122606955577386) (lf 1728707) (lf 1728707)) (node (lf 2105585) (lf 4563894308) (lf 2105585) (lf 2105585)) (lf 3441003))) (node (node (node (lf 5033271307) (lf 756683907336044560) (lf 5033271307) (lf 5033271307)) (node (lf 58827831861259) (lf 16912449612) (lf 58827831861259) (lf 58827831861259)) (node (lf 12544308438262509764628) (lf 990907379560972370) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599003) (lf 134148203774012) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 8265123213309972791320) (lf 14161191059) (lf 14161191059)) (node (lf 33538661834773) (lf 122607894986760) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218653) (lf 111057654333448) (lf 139103322218653) (lf 139103322218653)) (lf 3227913)) (node (node (lf 6107389979) (lf 119858042454056) (lf 6107389979) (lf 6107389979)) (node (lf 136901614280873) (lf 1099000914557960212) (lf 136901614280873) (lf 136901614280873)) (node (lf 66527500754985) (lf 9002812830075578630164) (lf 66527500754985) (lf 66527500754985)) (lf 3293509)) (node (node (lf 6509830169) (lf 9298167914032467279916) (lf 6509830169) (lf 6509830169)) (node (lf 50032947060747) (lf 945860937054306354) (lf 50032947060747) (lf 50032947060747)) (node (lf 16309182643) (lf 1098993765584617508) (lf 16309182643) (lf 16309182643)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 819754093865517108) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1098983324787834936) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298276040563618513076) (lf 8117369126630537445418) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81000834017453136196747268) (lf 1080943082922999824) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234445) (lf 119852807913548) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 801722100888010760) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 990902975675990090) (lf 16980549853) (lf 16980549853))) (node (node (lf 86321931657349) (lf 810733700471226396) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 122604942032908) (lf 134702591025331) (lf 134702591025331)) (node (lf 12987084341976450695200) (lf 1098955282677268492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 85835946946058649289785356) (lf 9298275998224501112872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126004372998078634) (lf 122610311200804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175161517) (lf 9002956945263654748180) (lf 16175161517) (lf 16175161517)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 1335372) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8043708256622689763380) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 12818366532) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 990889780730953778) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723147) (lf 837753097467314200) (lf 5301723147) (lf 5301723147)) (node (lf 7583637521) (lf 1117012562409111636) (lf 7583637521) (lf 7583637521)) (node (lf 9224371956933029609626) (lf 120952453365768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647)) (node (node (lf 5838921751) (lf 1008892084881096732) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669491) (lf 990896930777956364) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 1098955282677465100) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 819749695819005996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11658900734476825231388) (lf 909832139229970470) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7449960527) (lf 1098971775351734308) (lf 7449960527) (lf 7449960527)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 12482871354) (lf 3825541129) (lf 3825541129)) (node (lf 51132995625029) (lf 120959097602118) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 990893079265853496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715085) (lf 131951596797976) (lf 10805715085) (lf 10805715085)) (node (lf 133603213631667) (lf 12818645087) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057741) (lf 101162049536008) (lf 68725987057741) (lf 68725987057741)) (lf 17249018081)) (node (node (lf 10330428896601853558792) (lf 9297969753449839362088) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 122605479100436) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 945837291111481364) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 1826971) (lf 981879282807177260) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 105014769811498) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986896947) (lf 120952453562404) (lf 7986896947) (lf 7986896947)) (lf 3482023))) (node (node (node (lf 80396297311661228071944203) (lf 9297915697060171284496) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884532266470469812234) (lf 14630469716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248672326) (lf 1098993770618060882) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 120953259130940) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 6641584557038233780252) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412501) (lf 14965833736) (lf 64324987412501) (lf 64324987412501)) (node (lf 1135030266232520860) (lf 1098999263142838280) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522827)) (node (node (lf 12550643867) (lf 138549740404776) (lf 12550643867) (lf 12550643867)) (node (lf 1116994424628740248) (lf 122606955348004) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13282196226605860044840) (lf 7748461254658811691028) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3293511)) (node (node (lf 15100813469) (lf 837769590141796398) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 122607492726834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 8117333095634495160358) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 107213926809644) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 113261777895476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893197967) (lf 12818366524) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982748852) (lf 93463052255274) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86321394720901) (lf 702645110390882328) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154436111) (lf 981902372551442508) (lf 3154436111) (lf 3154436111)) (node (lf 50033349713947) (lf 945837291111350280) (lf 50033349713947) (lf 50033349713947)) (node (lf 974959) (lf 1098999263142936668) (lf 974959) (lf 974959))) (node (node (lf 6641530511650192507012) (lf 10469605404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152768102578) (lf 1004400582834143244) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843361) (lf 801717703512834060) (lf 1843361) (lf 1843361)) (lf 3440927)) (node (node (lf 85837127663781805736230924) (lf 6715425585324827770924) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 134155384815652) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980517037) (lf 828753594659684388) (lf 16980517037) (lf 16980517037)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 1335380) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8855401024664405458996) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618214931) (lf 115461539381316) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440393833) (lf 9003001997752602951730) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956875) (lf 810731501447970840) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9150593986731289870426) (lf 1466419) (lf 1466419)) (node (lf 53332555817037) (lf 909818389160312840) (lf 53332555817037) (lf 53332555817037)) (lf 9445859000902036996286)) (node (node (lf 12282159251) (lf 9298167905236374257692) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1098983321835044876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1098955282677530636) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 270351) (lf 102266124582956) (lf 270351) (lf 270351)) (node (lf 516143) (lf 105014501376038) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 990889780730806308) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 13745036271621) (lf 5637767203) (lf 13745036271621) (lf 13745036271621)) (node (lf 12349415590) (lf 131953878499386) (lf 12349415590) (lf 12349415590)) (node (lf 46734814781461) (lf 134155384815686) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 9002920936257845018680) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 981868287690899480) (lf 5570207763) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 12818087944) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995575837) (lf 134148203708424) (lf 51132995575837) (lf 51132995575837)) (lf 3219847)) (node (node (lf 12416393367) (lf 102265856147496) (lf 12416393367) (lf 12416393367)) (node (lf 66524279021593) (lf 122605479182356) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986815079) (lf 747678906030800916) (lf 7986815079) (lf 7986815079)) (lf 3522875)) (node (node (lf 1564815) (lf 8043708252224643252268) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 1004403883919212594) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577896691) (lf 115454224400420) (lf 16577896691) (lf 16577896691)) (lf 3309941))) (node (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 1053936882281627786) (lf 16912449620) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430134423) (lf 1098999268176199772) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084829) (lf 990902974870536260) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46730922074131) (lf 8264898035527627112476) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638464533) (lf 122609103093768) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 666609715228344332) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 12550627467) (lf 1134999473396219944) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 122607894986788) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 81368424349716) (lf 8255266891) (lf 8255266891)) (lf 3260747)) (node (node (lf 303139) (lf 622638) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 122607895019576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727329169461) (lf 828753595599355942) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p26890 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c863e2852a8e3f1f0c29541c58e46071238dc72103891c3e39281c48def1c7c0e246f58e3607120b8c70f02e101de37b80768dcf1bd403b40118dce0042371c6e300211b6e36d801087130eec1c4438b87760e2a252c501094911de281847688f3140c23c447b8a0611ea20dc50508350fe61e483f8888f0f2c2234f5189fe1452288c4ff0a21144e27f85129e7f142479f4f3187823cc2094c50902513c961048f249e270f047894f1f879e3c7a781c5831e053bd62f78ef49dd30f347744ecb84163b2a776c3cd1dd93b7e1e38ede9d7713b475d44238a1a108a13dc20904f509fe104827e84fb082413e44b18a1212c2202c3cd08090ffe1e683fe87fb0f341fe461f8416187a1a1c3c306850d1e1e1834686930f0c1a4444d879e11321cec3c107390e5e1e08396872b0f041ca4233840e08ca117c207045d08d610382348503082414042d984160b6216ec20b05b911561e78454889f0f3c227422d840e08b2241c50b09050d061e18340868b0f0c1a242e184160b8216dc20b05b50b7e10582de850708241414401879a1002201c3cd0805114e1e784528973142425c44b58a1212d2259c509096512de28484b69e370f3c78d4ee584163b92766c3c31d993d3e0aa8f4d8f6a1c2e3f4870a8e3b1c740e24f01821a3c041ec4f4b8eaa1e8e3dd87a28ea71fa43a94f4980b2078a7a3c177035d3d1630287df87b21dbc3ef4d6581ba384a6b0cd611ac93d0e38187de9e8316542cd85489e7f0604094466b841619c433582e087b30f141ec4e0985620acc4474d638cde13b434c4451879e11426b0cd611ac611a47044d6188c211746b04f3d88c23a0a79dc46908c23a1279cc0bf03c53cde36584d51e5607ac3de819b0e331d9c38c4f3582de19a421c84a49e6707e40b34f318ce20e5a788cf111bbe354c22d8de08a3313fc28c4f2f8b7a16ec2a44f2d8f6a1f9e3f487e69e5713fc0f584d50a293ca679488a906ae2562794c35f06aa231a74dca7b150210e45424c879d363ca40c98195190d3ca6650818f19253a6e64d8c8d0322336a745cd9b1d16117c74d4e13878a01040858f0107b111462f7845094a7294c46c4e0d82ea02740d74d659aca384c22f8e0c9e4f2dbc63c845f1899114607c84509e4b0f342c9854887330f041cc4f23838e07440b3473f8eca1cfa529c97506a6294a790c1cf03ba059a78fc0ef08a53c76285850709293c6e284850b08993c662b585690d7d0b1e10282c69e2f07cc0b34a0b91222a341578a0a9e2b0f3c07784509e2719c41cc4f119e22355c22b8d589e23119422f8dec9e1f0f3c22846f18ac201442ba80670baf1f2c2b2c7af0de10cae2b285d7065614ac11186e90f890e6e1e0839a9e1b0f04338839a9e1705dc0da4f098d8617e43444f078a9e15d2782c54f07b13ade75b8f05142a0d5c5154f059d6e22ea781c20300ea09da3b7c7af0edd1c0e3d787029e031dc4382c7650e093bfe6788cf708ba339277ec10703353a8e051809d1d4601640164efb8e761c9a13ac07504e91d163f787449df30ab443d4ef78a92182c2d14ef581f21152198c3bd06613bce376876a9de300dc1eb4eef8a1616b4016817303c51d063ff87408a2f13fc28b81990e271ecc336c7f70e2502be336866b0a9102ae0558015015d08c610382309ddb01fc2004eeb82da129a774c07f08051ee63dd87b89dcf14241e086790d7d3b962f780f905b906e62ef85490c5a186a0dbc1b7038e06e2771c2f708d203740864ee18aa2084a76fc56700ae0f8a76ec23d1db7084476cc0650fe31ca4376c7f10dd93b5e028814b00cd3b5633886be9da709541084ed1849e0a1c1084ecf83fe0c1c14682149d9b18e40a383448ef71dec3f787689d9717b433c82de9d93118406f810c9d8f07ac0e285150e361ffc3d84ec5821a3b0e39687018fa61c02760c70d0f761faa75fc3bd0262189c199864b0ea21ffc3f241298cde12d2091c129002e048a75ec3cd0b2602242004eb58a9217142f086be8f2303ac07481e28e671e443994ea38342069c04e81e301d2081c053802d0342069c75147c984160c6475a4739827a0d940b346e98dd21ce23bbc7af0eed1dce3f7877a8dbb1b743b947938ee61e463f787c68e771fbc39d46e18dc21e4a003c00700021e062b083e08dbf1b7c3e447758dbe1dd23bec77d0fc61e42372c6e50f011d1e3f787328e7b1d1c3f1873c8b5b05040a2802c8b5316b429785a88277050c09f802c827304ec09c802c9d7719bc0bc84b48c3f0c5407682dc8c33187c29886189d733ae4529834d12e93ae61a8835b12b13ade75b835d06a2231a75bca53069e23621cfceb71d720e7c4e484bd13953ae652e84bd14b53ade4e2839f14b13ad607685e505b9396e0e481d1036939367268e510812396a726c40b081a3932759c207004614ec11a4eb18396074c0da4dc99cce0c1c6e44eaf88c6115c7314ead866a0dda108c1ff04213a9e103853905ae08d26dccdb91d5a3a9a68fcd1f1a160bd469b4ead9d5a376c1738e349b7336e417e82e505f23702756c2eb060236ea755c855101a0abc4144ea79b723a9a754c0ed005a151416f4db99d520bc41838db89d5337341768e2c9d4f370c71582f51c913a9602c8ea380b6078a750c045024d33e67508ea3006200d467c4ea39d42325401d8c869d4300cc01c803f1911) (q (ReplayFast.packedGroup 6 0x18f48108bb2a053178c34b861c84f701f413d4ec382163b0c3d750278c7a0dda812c56100a20f8a811c10b1d86084a810c5611e0d406e0778124918b230c46084c11189404e130848c92a7123411b83c107860b6c16c8ee51f5e179406d8bbb168e2f04230830b007e1554109872f0e5a1c0c3e7810b12a6052c31e83771d6e2e9a246cb7120260f0c2468a14a0330e045d04f4ba02e0dd24a9c3c107860b6c2e885e50c0a2f02246c3c320420dcc0a5834b16e2406431e901b02c612345a38bbf15c600fc2a882550de2254c31481371fee3d2c23d5021a0362e9c80f84932031407e4a78353117540762498372a033406c1e18a2b06ea2e9c1aa894ea02f1aac1e186b9202e1972809d01317460f0c80c501ba0262e8c1e18b7120330b9c17a8ba7202a2f0280bc16306e5405632c8374a0270f041e182db1f5e17945a38bc106162dc2808c3bb0cc61efa807c04307aa40367b382108897112c2414f858bda3e12805c6630d15402601f820c833b023c0f4819c9f1302f47c44fb583e202cc7da8518a00f00d412885550602401603387f10425400e09986cb200307bc7ffc1550e161ed428c4ffd830619e425a4fad8d8e3eb27fdc0bf018200b27fcc16b0cc60e227fbc629026e0cca7fac4db03393fce099862508f13fc627187fa9fdf0afc2f983209fdb155c1ec47fb874e1fea7f5cfeb04b609346e54feb99ae093c656469f8f6a1edc3f387d30c961a7c2e54fe981e600b27f3c5191fc21d5c3de4fe5827600b416683449fc70b441cc4fd586ae3f527f0c3570262189c1994fdf828e120a452c4c111493f7631286469fab04c47ea40f381ee03cc0f14fdb89ae136425f893c9fb310a475e4fd789ae136426889389fab1b2c0acc1ef02b13f4e009801d01593f461e0817703c53f3e0bb839a9dc704dc7714fcd85c63ebc6dc4fcb80fa3f262c6827e9f8f05dc7894fc589de07dc7854fc3826e18a40e2875506613b3e27f81331d9e14627dccfb902fa0b627e0c5590c2d3efe02782229f733b947dc82da9f7b04040f3819a9f77198434547158e2a067a7d3cfa703353ee62f684b49f6f1ab476583449f6b10647d9c7890f6d3ec626981ef1f593ebe07682d89f5b3d4476ecedd0d113c163638f049f570f3c1e684b29f5305dc0d94ee38c520cc20cbcee3032d1e36387878c8e331c640ce4fa78e2e1d723fdc16b0cc61fec0ce4fa582c6048a04ac0950dfe1dc27d1c5751f431b7c3b54f9f842e099a7c3c3c11f0d3e7676e8f509e9b07ac0818f4d1e553e6e0bc84eb03693e660c183989f2f14bc29f861a85ab09e416a4f95820606627c9cf6707b11e6e3cd87b10a310b5616a802c9ddf027c777438b82d60e2a0bac17302ea00b21c5c3a707151e1e3d387869f2305dc7864f8f8a323d367a6815a9f1b18c435f4f8b87ce3e262dc84189f0f19d41cc8f858bd21afa7c1c2131efe3c1a7c0c5751eff1b7c3944ee183d23aa41d38ee09efb1d543dc85129ef71b1c7a84f7982523b947894f7782d60e2e331838a9eeb163413e4f73822e04440164f718f821e7c23d4f6f80221de41f141598a323d340ac4f6d842e098a7b5c19d0cda1ecc2894f6984263d9e39887709ecb07e47ab81d902cd3d8e33483e7094d3d8609d83469ebf02f420d4f5d8cf212e27adc59d0a913d66050809b00593b8633184db0d8e3b827abc1f901b13d5609e83449ea7011405347158e2a1c2c0aa471d8cda1c723fdc68b0e331c643fd4f35827a0d1a782cee11ea13be60bc84b69def060c33c84b69de306743898f509dd719bc25b4ee38cda1c22770c68b1dbb1f443d94ed1818a078a767c6f50f613b1e0e287c29d7f154c7a247d58cc21f52754c6c709b63d42751c75f0f79294e3ad8388900f03e42f782de900b004c00f81269007011475148018ab23bda3ffc4ff1d8d0cae100832a8a2f07ac28b47fd806a3b7228ac6cb0a291fde1ab8ebe8feb082c75447ef8a023cd23f4c0371e091f8e7948a528fbb0adc77c47d7878a3bc213ac58304e91f562808eea8f030f1c3c047bb8aaa3b3a3d7c1ff1dc11e2e0208ee28ecf1544768420d83fe0832139c20304e509de101827687bf0f1c1ef43e3878e0f8a199c3bd0665088e1008222843f080410f4221840208821fbc3c907ed0cbe1de832e865b0ef419642a3877e0a8a109c1ff0425083e0ff820e84e3080c138421583fe0852164c20505910b1610282c487af0f141eb43d5878a0f521edc3c507b511161e5844487c30f1c1f044438796110a253c501094d106628284188e1f1d9c38740778ece01da3afc7670ebd1d5e3b38756838b1eec0e247178f761c5a3b2c7bb0f151c363dd870c80231d9400847638eca1d8a398c7650e611bfe3b286fe8de71d94379474b8eca1d2a371c7af0dc51bf63d786fc8dcf1f5c37347d38fae1f523c4c7d70f111e663f487988e9b1fa43a6479f8fd21e7a3e8c7f70fe91e9e3fb87a68f2f1fdc3cb47838fee1e0a3dfc7ff0f7d1bd63ff86f48f4b1ffc3d2479b8ffe1e6a3c2c7ff0f091d6e3ff875a8ea31ffc3a847cf8fa61f723d6c7d30f591d863e987608eb31f4c3ac47438fc61d0a37cc7e30df11c8e3f787228db71fbc36d478f8fde1e3a350c8070d411f1640086a08f87201435047c190061a823dfc7fd0d4116163e885848e4b1f3c2c2452b8f8214aa391c7bf0a55) (ReplayFast.packedGroup 6 0x18f432e8b0900a23d2c11b82130e5e1cb42b2876f0f9e01941ec860301a6118c234867d167631ec5b481ad12a53d2e64183c31e960dcc5b4901d829635962348d64a02b0f0c80a90610c7a41bc11b901ca0df010c8368212a0c3010c1e1837706ea052c11b82130e5e15943b783d920a62c34234816315b5414e0288066a02b158402183c70d560f0c35c865d14562ecc028825504261c9c39786dd0aca1dbc1f180670fd211c40a58eb7092a305c28d8463181d2ece586864515d92bf65fe907520de00fc2f98bfd20c22bf462d907915f12bf62f9906107862ecc5848afd046e094c80a8aec976703740289053200a304c5d98e1308ca31ec83bc65920592ece1e1814b1765401601f815104a24012837c5f317fa41d4021906120ee41ec028905316d2404c609825120fa084c5eb872f206a0a5c837507da05e30ba837c5651676034c032505380a2010c1e2855907860954837821320a61a5c39787290fd2159436f80672042052c31e83770c363adc2f18c0f08ae302a83dc5f320c2010c5fe8c5b20f30954109872f0ede0f5c6278bcd183e40be1e0902e989f40d414b904f165a1024627507796122be483a8afd04a62bb48098ada95fb416402183c50ab207fc35981d50786084c393872f0e521b743b786df07ae408431e86190c361a5c29c85d10a7e178c11a8723096a012400e83e108060fa457e5075986e41ce6238af50ac20f0c12a803500a2084c39787290aca1b7c0338575029618f475b8377180141c629c861ca0df15842ac825504261ca436f85730aea171c31e85a320ab14fc30b4bfd85c6419c5fe8b8520aa2f925fec2e320ce2ff45bc906f173a0bc45c050278296409a837cbfd05c6419c5bc906f16fa404c5a182ef170141be1728b8097fb0b8c837906105da0bcc1738c3317fa404c5aa5061a0ce2fe48308bf520e209545745071a0e6010c8388210a0e70a1481a8bc5051a2f82838c5590e5e1ca43b786df07b2408431e861b0c32178c34b8bef08ae2fc2837c04305c6419c2f982f506160c045ee8be917ea2d347a5823720de1cbc394876f0dbe0f642fe9020a0df08443b38285206a2f127a5c3c31e9541b639486df204141ae7c98212a0330f041e1822d045e007c80c506988be3e4a833c3c10786419616d82d90a72418e00f8234a0630f041e18c4b20622f92830c3c107862fa48188c5ca0bf01f4141505d8a6e156c776841307c1416e82082148f030f0c116822f0092007429b8af915fa10042098780a0b3158457c50578e5e1dbc1eb505585da306a829c0350ac201443b8876b0de61cc436f905180ca084415a8572a09f0f04826c59301120a0a825c7a30f85411e01a82f50f5d41067bf8572a06f1c0c0865033855e27fa80cc53905c13f0e209857b07d23bb457e4ee98aa23e043d74ec38fe2019a5e0c7f10421071628280bd03892efe06e82f31d852eee2ee8722976f00fc17f81511d852ebe00e82349757162c7744ba7803a029a5d1c72f0dfa025a5d0c697063d2dc62548ee8963301d42c183f895c7146c24a4ac78bc6123634b85590c290ec62e882c8800b00145d540b988d20f62002cb71177e154424682e32066001401f82150e5e1bf407e83c1039a075405c8ba307622c640d7818f123a0e045d0858d050601b40448bb6876302e45d1903320320ec41c0829717410ec600280fd091a02e418e8b71177e15441719033007e0854396876107820ec452c810311960db4571895e81732b1c5e08bbf16e212341e08317207a2e9c5dd8253208e2dc45df8551091a0b8c8198005007e08543978703208202e45d7810c81732b1c5e08b71177e154424682e32066001401f82150e5e0e9c05c8baf88be2eba563cb71177e154424682e32066001401f82150e5a1f3c39787030e4e1e3c82080fd158e0f041dc83c30be640dc191832106960afc81e8bbb1d921184222818f030e062c3038b19074e26fc52389fb052e3f0c14e8ba0a08b1d545a3c70d02a90016131848d168e001418d8bc1206e0c545d18bab20662dc45df855105c60f04822904b041e25044af872f0e5a0e0437e87cf1742180c2c68297074e0a0c58c806d011200ec5dbc097176e10245d7504b977e093c5b84ae384aa2b8a822c3c30c7a058c1bd4005a0662dc45df848d07822e9c129904506322eac5d182611282257c1c08ba1052e0012824c3c313f20d5c45c504784c2257a822cb71177e2e9c12986ab0d722f0432e864504c225d2819cb7120660a1481a48418a3613ca05cc70320822dc401f81ff091a0b8c56383c107720f0c085810d03ce29fc52c8a0114962104308816b026229f47f08755038a02e405a86e2a087178c30a50378baa40dc5d1504181be03745dd903d174540fe36187f6a07b0f041e1903b81f217bc17050398b16168a81bc3c1078617442e982e101f22eea819c287174100165d3825f2065000e001800504ee1cf41645019878226fc80c827b878209ea81ac3c11ee940ce58c81df039a2b8c06c80d304ae21b2818c5e505b512362468b70a05f0e0450c49538a3613ea246c953174612341798b4705ce2e9c17a8bc120270f0c0b18bb38cb20dda246d013091a08dc5df8baf00861ebc39787290aca1b7c5d9502b835a3a825d9cbaf091a08dc1e1902b06ee052c571806700a22eca816c6970c3140ae5df848d046e))) (q (q (ReplayFast.packedGroup 6 0x16a429b858b0b1a0a1411a8c3b1792012413a8af5006a0abc03243b78cce084a137c005000e2bf45fe83b704de1f343988213041e010c14290350dc72f241468c1a876f0f0c11b825304aa08bc80c8aed161a14b429c8af515d20c6c1bd861515b6052c34b80dd160a1194709426f800a001c1db8c370ac215d42b98af5006a00140038bfd189615642e38afd0ec6183c34b8c1b121e169c142820f0e5e159439386dd186e15840ff805100ca0abc37180fd04dd1b8e62585c70ec61a5c6218c1b039a07545ac81b303261b8c488490f986e0f1c0ff86b3078207541e185370b16163411a8c3b096e2f24024801f00ea0a3422982e115ea083c61f8be5006a1c9c07386da8ec7156430a853f0b451b8e2b280fd186e0f1c0e681d50976116c61f903d18360c740d9819306962bd402886e300ca0abc487426f800a001c5fe826f0ccf00d457a426f986e158410987270e5e1b742b2826f15e90ede002800715fa2ff402182130e5e1cb43b7876107b20f5c1db8c5d189e2f343338b5d06323d2c5f48c1f18ae0e0414684df09ba0ed2333c55908be11946298c570bc6199a1dbc005000e010c5fe82130e5e1dbc1eb83d90e4e1b741e281ff0786158483785730b8e0edc07e845f08ca1d8c1a586e30092014411a8b0d160a14b429b86970b451b8e36483e107c616cc3128fdd0fd61e8c3b28479038604d420c83eb0dc51d8e2e3800515fa0f0c5dd852d0a6e168c191831d0d2e40f463743b7800a2ff4003906f0ac2010c109872f0ede0f5c2b287270dba2bf41378adb076e0c6c586458587820f0c254c0ed05c10ede5868f4b160a101c134878084df1b24028905300ca0f8c0a581ed055e4124046c1331fba01de7608154800f2bf45fe83c3170a2e645c483c500ee001c13787790dba1bcc3b18769158e2d0c0468b9d06363d2c5be8b9515be00dc3f487d704ba134422b902120a62e441ab85e31e2a1214527408d96862e241db808d15be052c01b905304ba058c5be43b796862e242b083c5046e40842b986450c862df418a8adf16f22e0401b805100ca1fa406982b5055e118c2fb83b3076e2e5428d83830a2e281a137cafd170a2ff403b8b99000e2e242b084a91686010456387710e0a1bcc5c68b9508ca161411b826f0ae541861578a0084df2e545a183c10786418411a85391702064c137810ca0c308dc5ca8b43039a07540248adf00ca2e040d98193055e24425c6cafd170a2ff403b8b99000e2e242b083c3171a2e742ac86970c2a14e429f822f0b4608dc80fc5c70ae52e362548b4315fa2e145fe807717322e242b08469171a2df456f805107c611c42c2836d15c516161e1822f011a14e40a5858489532bf45c28bfd00ee2e640038b8909522e5480f8b7d1e962e74322902104ba2b7a80fcb891732158456f805107c611c4759c16315c512a680f84a9173a118c1ec876d0f9e2e345be831516f22e042ea86830c0d2e363228a7c8953407c5c4856106363acc5be87710de62b7c028825d204215cc829806502960abc824400797122e643e387cb0dba1dbc5638b4309522e547598b9d08c60f641ea803d000e101c58a8413171a41762c58eec9d672e241e18eb3040e156480f83d907ae115c203840d17222e3458a85e301de162c03f80450a9200b4024905ca03f00dc56f501d880e126453344a997321f2c3b78ac716861f1c2548b9d1e9715647a544a9971215841e284a90fd22b7a254c6dd078a11745c8903d16f208142ea872309521f5c56f5007835a0482254cb890786401c11a85391e2a3c7c23884a907be0fa45c650078af6012400e83e108260fa42008b8c9e970f0c18d86970c2a14e45ddc269045d2b1e02083d908be11a42328b91173a2b1c5ca46678d2e18522c2c3c10786384c137c0db01ba0b845bc408d87861f8c1bd8b7c80ef2e245cc83c3092601dc1b78adf045a08bc80c8013003a007c29b853916f20f041418b75040a01442b083c5011a1da436e83e107c6104c23884011e1e2e345c88583177502361e287e90fae023432c8b9c811b118c22e8469172a2e445a18453024212a40d68b8d08122c5203bc63d17122e6435586b916fa19743068adf0ac20f1401b805104ba1bc481081510f8e1f2c5a186dd0e8a15943b7831907c20f8c03283d716f22e040598471040a3c545c885dd01ce1c8c16486db0b6e09bc1fa86670706023403b858495fb2ff457e8b851e96401c2498afd17fa2e147a590070cb22bf45fe8b9916fa0f0c56f825d04d2405680f894aa00f2ff42ac906716f20f041e1861b0a7214fc11a8b81003a40bc1418b749e972e648338b7907862e747a58a2b0c8a2df41bb814b02c635945a14f4ba0ce2de45ce85d5040a2e6435583c30d7218f432e8f4b202e0dcc80e8b429e972e2456f8051006e15841e2823720421f1c3e586dd0e4615943b783e10af601941eb841307d2034c5c68eed16292bf65fe86ab07861ae457e8f4b18b630dc62e83c50086401c31e865d15f20954109872f0e521dbc36f87e91e0e1174234855b18a62d7411a80ef02c6004c0925007a0ce2fa41e18a2b0c8a30141bb8163029635945ae4f4b878641cc80a8c831e9641840a59075046e08b41ba80491612401c60950758086084c39785650296414c584506187863adc1bb8c129e974054641906717ea175402186ab0d72) (ReplayFast.packedGroup 6 0x75425c8af90eda0f6257cc67d00821c04370810d088e061426784f917292b9e020845d0fbd2b1e5638b74949b40f429f890f16ea2e4422e8ac693eb40f41e083c305b23ebc16d80250bca0f0429f828316ea2e745c88b851686117c0028b8106120a6c4fa42bb82a2384a15cc0b9170a153c5cc40b9800e0aec15c80b9207a00145b48c73149a08e4185845f04dd293681e8c7308be010c0028c830b62304c5738a4c95d3007405440a7802e00940534ae787820f0c17182ff05b6179460b4adb874e257a56bc7a116911f861d38a468e5708e400245b187820f0c2f2831705b50aee05c8c46857300141e083c30f9216147d7853f0a620b8c18a85b11652300460d8045121e08ec5e4828d041e1c9c395873b0e86243c5e480050576032c14d82b88577243c5e4800504021aac14d8275057630ec2e38bab00fe168c6b180a68b630f0c1e08faf05c6001402185b10fc21cc4567c239042516c602183c307823ebc18a82e30f9240f400285b116662cfc590845d14992b1e002829b1401293611d906a85770a6c15d490f8782417a2d8c04500860f0c1e08faf062a0b8c07687c9207a29841098a4d0e5a1d642d8890f159e11742318ac718dd2b3e487804314c2084c3968759008a31dc22b8c7f158f06b4090814b06c1243e0218a6120d516c61e183c11f5e0c5417185850ba20afc2d8890f0c092986002823b047a2bb2526c63d00860f0c1e08faf062a0b8c3e4903d000a085c109872f0aca1dbc1ec890f149a013c033814b04be1f8a526cb0108ba2c32487c3c307823ebc18a903d057e16c4371c45d181502e681e800507820f0c11f85630dc6010c05c87c90b0a3ebc2e882e3062a1ebc393872f0e5a1ca43a385650f9e1b7c487804f00ca1e24110490f96022c345d9845d0c090996322860481731b8c0218005047e40f41e083c301722d8c487845d16da179416d82e3062e1ebc5a887290dbe00142b1821703b607341e1816704ca3ca4783490f80860f041e1890f05c60b6416d80250a7e0a0c5a483d90ee21cc43b3490f8086001411f8f930f5d02e63718043000a08fc48787af0e5e1dbc05c8043000a08fc3d7903d07820f0c8348c770bca0b6c18b8c0b1602013c802490f8dc6010c0028563207a0f041e182e306160b6416d80db004a174429f85e505062cfc5ec8c7708be1d9c1e2800504021c9c3c78723088e160c24b8bab18d51b8e15f83c107861b8c1718faf20620c2c5ac46e39652001411f890f041e0a1413d86e2921f2bd43938747165200142b1823f009e08843d087f785362f223d0c3c10b1a417a3c4c2af0ae51e0624c83f88eaf01942eb85728d430a9c50446678ac215ca2fac2af117116c61e18c170f922f722c0c3c104d90ede82b8212876714fc141438580863e4c10842c5806e0f64779806484df010c835426d8532163414140e1939e0d5c4d940cf8a6e16aa002c005000f001c2a8854f1709001e6238557173100160028bfd15fa001c0ff80e1188e316c021826f1612014416282130e4e1cbc39685650ede1d84033806507b20edc14281ed18b6311c584805106960f1456b83c107720f0c06780d316760a5c5eb8c2f04da0dbc4ac895f02620e12136cad703b60f041e186b90766291c1c08bf5207a27e4136848318e61b6c21e8a4c87670f041dc8131070a0ecc81f8a60870b0e041c2832d0ea61bda1dbc3c3206a2f5c143894106de273c4ce89b3055e1fdc4e686cb085e272a162c24d161109be609826f04a22c22137cc130086316c1e086ab0d72084c393872f0e761594584805100ce4014032814b16d20b1432e85590c220c645fa8c2f076e09a40698b3b12be0a5c13743b7a06a16ac5eb858b07020a347818c66858b304c1e182690fc509be1c08bd681c300140038afd17fa1aac35c80e10c7a09bc32e85590c220b1433382c507860edc2ad8bba87bf14dc2d142c584a60954576426f800a09bc31e83c306de08bc2ad82c5076e095432c8b0c876f010c7c142c5800a0f0c1b7822f0a5a312c57a861104aa199a137c63d0d560f0c35c85f30cba0dbc11790190ab609bc57a8be504aa3e04823426f80861e047c140e1800a001c0ff8afd17fa09bc1db83c500861e0410987270e5e1ca436e87450aca1dbc36f83df0fae1fa4234846308ba243c5638f070ae618fc32185f50e4616c4070805120a60f841f1806507d202cc7f984190f121e82070c34b07722b3c6278b5d179a0c542c08be9183e1a841c0875705920b140708332958f0f0c2ad8561045e08d45ae8c5706da004c024801f0242019406981ad1659243e02185f3121e1584629903d063d243e7838645180a303c028905307c6052c2388ae287bf2ff4003878120b2010c10987290dbe1cbc3b787270dba0f142f981ff03be073457c906f07b20f5c2b985f5176611a423185c70e462b6c5828eb308e20f7c2098fc301b2146c21a478180860f140ff83c1078608dc12a822d045e406482c801d0a6e2ba414185d515ce243c39386dd0e46160c3c0490f87820a0c57387bb15e10ede48783b7186e158439486df0ae61ca436f8c370ac215d439785650e4e1b7461b85610be61acc3558af5006a0144829806507c6052c2388495055e146c50085f70d322832487c25515e9199e0028c370ac207fc1e183b70e4e1cbc394873b0aca1b7c2b985c70b46)) (q (ReplayFast.packedGroup 6 0x31d422e869719092ab658f85090a162acc2868aad07ce2a5237ccb6b08d2117c6428b4d18e91bbe37c86ee963f2c8463440318062034c1488bc100d52c6e59e854f164e2cdc5a48b2d162601045a883d90ed61b7c58d863d00822d441ec87710de61c1478e814b163e2d041848e130016019c56c4b1f8ab2186430d86970bc6179459c8b35163e064c06f82ef02192cb65a48b3d16ea2d8c5b48b35166e153c5bc8b2d0de61dc43e683d91636115c31e902d16712de628381cf03ae142409181b50d2e13c25bacb69166a2cf459b854f0a0e142c5a08b6308ba0f643b8876b0de61b7c5968b1b16e318f424a4b698a16142459f4b4996922d8e0218b1696bb197478e4b49967a2cdc5a44b5581ba384c0a58f1c96930b8c59e854f16923c7431e8b1b0f9a2c5c398821296932d2458b4b5188d2117c5a08b35169b178c78d4b4985c6084c397856516592d0e0d784f2967f03bc2274b3b879e3bd259bc24f162d2cce3b586df0ee21bcc2b080510ae60ad40324b2d82962b648298b2e964314242868b1d8b160ff258dd021165d24e649c84c112692c5633c81830735176e2ed866305912c4626b86471e5a3d42586c20704c12c2627f84d30bee1454580cf2d0c8d229645088a511452bf63688ed495f30da41a34ae79f4215ca56fc0f31e1d2b5e02b8220959f0cd411a478180de102c3c04ac995920bd417b8c949593325c1858caa92230a544884a0f886e12ec5074ac78aaa0c1c14a8ba30429291e184818f1d91286e33784b0941f12c424c840b152d27f624c8a96928716342d34911860a063c7628214921f162c200490b8b26100a45bc14b09291fee0b2815f03c51d86278817909f51d0e27884fb0e6b05e425c471b860e181a373c56100a20f82246c5631f7d0fc62b0857487730cd416e43b58c723f7a1d8c04304290b0e01d8035191d0af613c817f0729071607382ed0592071410a42b984420af43a1873484f708e410842758636404a139c025015108762aa85d504260b1c0e2c7450e4d02d607385dd088d01c608580b900e2306c05a8b2483170a6c13a4187838a1f0a05acb550086155c5f082f3016a1c9c397876f0f422f1c39d800504020a1c14d82751846162c1ec845f08ca309c5b88c2a80e3042c05c807116522c7458880430aae0bb406e818b042a1c9c397872d0e621d14381876104e60c7419081870592174432c8559091a185459b867d03260ed20c3c0dd043a043422f84651666061c59b421d87022c6c06e83c50786064c1d38b370d2e295450682c3000a08041e0821c84e703741e28585134609ec1c08273163509ee1e2800504020f044f8821b0db601b42c04273800a08041e082c313e6087610e821b0e421b6c2bd806d0505062e142828d206a2c6a038c10b017201c40c580b917ca0bb400283c10f4222dc5e4418b96b22f9418e832103160bb43d0855917920a341c080dd000a0f0411c829b2012250c393836f0e8a0ec430a418b96b200141e081cd03aa1e8434b8bc9188606cc1c08193121501c6021855705720b8c18e8321016a1cbc3818071169a062c139845f08ca2fbc0c38bf084e72d3400283c10cb2156413986970c2a178c5f780df053604344fe83a7141d09ce5a68005039a07545f881b303260a6c488418b8f422f12038c0430aae0b8c05a87270e8a1cec038818b04e60a14146827b169109ce56b8381148e09cc138852906530034164418b8086155c17180b50e4e1d1439d800501ba062c1468381059214a414d827283171e84232845f17a62f540c3c5590bc61a5c32c8614816b2b3c002407185c6155c02180050ff601c456780dd05c60f14002820107720f0c393872f0e061dbc08683db0316061c50d8a4b14020ca4161821d04361c8c36d857b07e202d448786e715921c6a50dc3c114b11fee00283c10f421fec5a442b987820ae45638b4d05da286c1c08ad6958f0c1451042b985722d342348bf908be2fbc2f1846517e21a5c4fac5590c390ae615c8ad708be11a423287a117b22f4c5ea855920511d2632c861885730bb4817410b81722de45c28b1502160ae43a48b4317020bbc00283c10f422dd445bc381116d1d2605c8b85162a042c15c8b8116fa2de44fa82f10e9127d61e08b8101722de45c28b1502160ae43d08b750702001445bc29b13e11d268098b9c85732de43a48b4305722df418d8b9d116e2e04038c381000a0f0403848b7808a11742318b91172a03bc0b190068e930b8c5c08b7d16f207340ea80fd064222dc0c281b30cb21a5c3a4474b85921d2c3904749808203743d0855916ea18541c085d10bc60b245c8874908be40da45bcb8113ea0ae400283c1070222dc485c29b121522de1c08b7d000a0f040818a47116e0db44a18a4d84822b7a523c29b000927d65c0800507821e845ba87fb870201c614d89fc80a71f7c3034011840201c402980108217042c58a458587862852085cb790f422dd4002832707820f0c5c08381148d02e681e80b9170a2c545c889f502162e7418c8b4308be1e8456344b5874e2962085c0b9162a042c15cc7a116e9042e05c903d1722174c15c8b1513ea0b8c5c2845d149a16145a183c107860b8406d8ae70c0e18143618041000a1acc0ea8af91756125c25a844709761e54382810d0216079c3fd829b13f52be65c8845d0ba62b9c30380410d66) (ReplayFast.packedGroup 6 0x31121eec77307920f741fb4295881200f4008854f169a31c403783c90a1614242868295152a2a5c548885f07b610fc3b483dd8db60f7462c4295881200f4008854f169a31c414a84e50be6022c3af849d08762e5a24ec5070a16073c0eb849d08722a8455186c70d0a1fe43dc8f2b036a24aa21dc2950116142c2848a9f154e10ec0e781d70a1206d4616892d074e0eb40e28a3106322fca3afc59f0e03078428381cf0a1a1bbe06c843489cb142c28489d70872275214acb97052a30b204bc6f900de2d34358840b0e02153c01e875f0dde0f5c3b886ff09ca025c5c9829518511396283850909921392377c40b01161bba3afc457141d1c062058b4d01161ac428381cf03ae14246208499141e2a9426a81b512591be65a6808b18c2319461e840d08ae1bbe28381cf03ae142454b8a99098606d449444f5969a022c0e781d70a122d9c5b081b116ca126427a893508ae2d6a27acb6116ce2d345b2849908161ac450785070a12139626a8aa4816b126405a44a58bca03b418c82de876330941768bb918122fb419a87c8858f155c1d841898a121434549410f8a0e142434b84f681771bbc0324011989200445a68c750176115c08740bb858e062405d42c78aae2e6a05dc0110176052c283850b07b21dc439884950cb230545858b9b0e022cb4109410f8df631f2008c5070a161424642801118922c842a98c69080e102463e8b3d0df213cc2788185035a19f45b5804111660b1c63a83cf1dea3c6c5fb85d1021d0b1e2e98aad1d9100466248c850df200440c4c043173502de0a588ca802302ec0a588cb190a00442e980b70aa60f6c3b687cf0c02062433e88a518f9062624c8b1e802302dc642855307b61db43e787690e8a1dc405d8ad50a1613f42848c75079e3bd45fb801116d22daa008c5d50e0a154c1e282f70f160374303860503ce05b42ed82c9058e133c25283a702621ea43d587530ebe1c3c7f080111eed02de642855307b61db43e787710e0a1da43a283c501762b54285850909ca31d41e78ef517ee08142ea84f518fa2da45b582f70f16037430281e703120b1c05b84db0c0d02de283850b09fa14242868abd156204dc7f980b70def1e7c37b44f5990a1db43e787710e0a154c461867d0a1614241e78ef517ee141c5b484f516d606143c548c3990a142c28483cf1dea2fdc2ea80bb0296141c5b8860089cb32142a983db0eda1f3c3b4878f0176052c2e98443088e037c27288c511861804465c63d1e39231605d814b0d521adc1a58b5c918702ec2838509156a04cc0f786c71e9e3d42272cc850aa60f6c2e9876d0f9e1394462860689cb154c1ed87690f1e174c22380df0176110c3b688c309ca23163418c3089cb1eb43e7855309ca400c30046f988d2117437c8b6a8e0309445cd40cf8a5a033a05dc50b0a1202ec63a83cf1dea2da42278f1b169a2fdc5b580db0ba2321417b810f18fa119c62485531c25043e17b85070a121c0427884f3189219f40c285530c0e3d0c3c540bb81762cf42838509119632142e988c518fa13c42798c490cfa06140d68c310aa611745b5830900822ab408748cb8df631f4462cb2118d212644628457189123165908c690a122a5c2038c4881772c84634850901761bec63e840b18922d3463a849908ae2a5a37dc697114902ee05d8c850df631f446088c51186232a462cb6918ea312422e8b2118d22e6c2aa803b118a10241ed48c5807615543b8873105220852461c2fd1861230604588bd8a0e073c0eb850916851c062348c488df732145908c6900de102c46288c111862dac0c880970df61c0445e48cb82c63052462c03916d6230e5908c8516d231d422c8c690d62283a460c291173522f601c819108ce043c459c309186122c61ed8f6707610ffe28585090a1a0ffc1fe80250a7e1152452c5070a1213c244ec5090a1a02242c98404882f11d42398417082a3b1a37ccb6918e902ee284889d0a0e1be433e84f0816f02dc05d86da8df322c444e85090df223cc34b8c8518922da4474845d18e91be65908c6911621be42868b69114a10e463a48b18a1214345908c69116223cc47283e711c122c65b58b2118d22274284850d0d2e3214624846911d2229646e83e711c52276283850918fa22744608c7d116622c446185070a12227445288d30d62073c0eb8c31036a06cc18d88c5052e0e8c1cd88ca9167230c63e85070a12227445288d3039e075c61881b307560c6c45e48b18a0e142445884c11165230647988c111e923162838509118923b628585091675228620683da913b23b40e781d7186222f444e88a1036a01145cd82ed17ee228e0768124914322744768122913b30c463e8507039e075c2848b6b0366064c451889d114123b635886a911da1a62556cf430c0d227625f889c91df089c2a448d391a6230e4618aad1909230e63e8507118631f4283850911de23cc26b88de914b229455988ef09b623ca559c4c3099e23d2476c5070a1623aa469cab3117a31f4283850b11a623ae308849491a7142446985071187230c47a84c711d5230e26088c1897a23b245ecc7d0a0e142446188c1097e22f2596c2f918612ace60a8c3105f22e6a556c6b10d5217cc34c46f98a0e142c2848aad0df231f45598abd098a2a82559cc7d0a16142426884bd153d1be65568c490df2142428384f116d2)))) (q (q (ReplayFast.packedGroup 6 0x1e3c05a8b7b031a12940058b170d62075c1cd83db8b1a0a5c1fb43b1831a07841d886fb06f2304417c8c2c876307840088551031a002c284815917560f741ed8c3d0086115c1ec87710e620fa41d88c25047e0844142828d1f962f421fbc07d04fd0fa617c8c2487bb2da41bc8c0d05f230a21edc18d0022141c2848499049e0de4134898312f613444c643798cb20032186c30d05ce0be45f1430d97fe0bb45ef42058de61de20f0c01103c2081431e855109ea093c2ba87cd0e62083c14ac28f183908160f0863d001600442848b1b1756093c1024221880e27f2102c0430aa2084c39787290ede1b7c1eb857500c21bec203829483c307840df8c3900222bdc01a855104261cbc2b28f1d1dae2bda0f0c1bf002215440c68b69001614240218b1b04262eac39785650ede0f5c1ec86fb03c2115c62c8f1d0296414c58341e198e2101c63041bf849e00420c6c00b00222c4c5a2818d0aa22d6c02181bf0ed61b7c3b887310ab207843b38b4a837f14245d58b6107ae101c37d8b66831b2dbc0058b1300222d142a88b5b008606342988205037e0f62102c45d1e362d920c6cb4500862dbc0c6850917562d841e4855103fe024c285822107ae0f6422e8b65079e3bd42278b57169e0c8406d8307061a14ac3a586df07020812186c5090a1a0fb41f48a36844314245d58b61079215440ff80930ed21dac39186df0b0608165a581e18aa2024c2c68297049e407c2d341bf8ee21cc41278213060e2d5a0c6c50b0a12174c2ea8b6516762d3a0c4c1ad0a0e1424279415996362caa068c29b057100f6012811e801f013c3fe400b9642002c00780d10116078428381cf0a1a1bbc00880e30e5a1f3c397876f007615445b485070a121bec27984f1030a19f42cf8159007a31846368c250ba6117438d415981c61c9c148803b0aa207fc284850d187a310427a8c4d183a0f2403785d30e462b1c1f683e913bd04d6076811e81c700ec2a88291049e0842068c0d101c6022c38040e594be0abc4fd40e381c62e1c2048b8e81c7002c452859f138103461498b82819b158c0278249044102ee2a88ed2812f160c39140558ac22e2a01ec40907ad003e460800b8022025c0058b6116de2d9c5ad808b039e075c0d8800f16de2d9c5ad84630816142454b400f8126118c2a6803d11421db43e787690dba0f24561850b09fa142424c849b16ca0f3c77a8b4f040a1754007863f0c861c8c2be83f30f861e8c05d847708f201541f040bb8a0e142c2868aaf098624ca049c56116bd003e2ea86010d062d5a006c1631e39002e1ee809700222da400783c50a9e00f4206800b001a318463684570ba60f6c3b480610e4607fc5c740618ac23142006c40d007a00442a783c516d213f4037809315a631e400684630fd21da43b8876b0dba1dcc37986df07f20fdc24d825b18aa1584028841500c20f8a049c40d007a115c3c0877b07b500365b48b0280170f7404b800f00222da40058c6118f201bc5818b6901a60032030c57500ce18fc321904b1fe500362068463007a153c1ed87710dfe024c0ca8c28801714a41ee8097001e103401e80110a9e13f422b83db0ed21dc43c786ff00c22b446368aff0176111c006800b01c603940c485b701a204d406682c504aa2e3a09ac78d08310346206803d031a034404940bb881a00f42a7845707b61da436e80bb0dce314205dcad1081a115c27e80bb0b6e1994206803d0a9e115c1ed876d0f9e14a426086010c7e190c3df87c30f6204d40df8518826b1d9420c40bb8a0e2a62030c3dd012e003c206803d0022153c22b83db0ed21e3c294852500de12642218447001601845cf8b0f0ed61b7c3b887310de6103401e854f04aa05643d785730176019c364835d01190186294809707ba003c22b840d007a00442a783db0ed21e3c24c84470886002c3b586df0eda1f3c2928061026a18043418af302b3153c12a8574826b153c1ed87710de6191409a814b02c62bbc12a8066826b19142838509154a400c46f4061812e0f7400784570a52103401e80110a9e0f6c3b4878f0932110c223813500de02d43b586df0eda1f3c3b886ff0a4a1aa428386b70a120de47a286010aea1a0c340849d00c219741a588e9156a0c340f78b470e9d01862838509157e23c426d835902b20184049449d89262ada1bcc0110c8a0de420bc16316fd0de600886430c8a18fc31e8529016a2dec5628b7f15c20c5420b823704920de419a8b72801f2da40088c3d189a31042a685d308b2127427a800f09ca2e1a007c49907921e043bf86e50dc21c7c007844689eb158461c44e59596004431f8643007611642e9854d15ee095420b87950e620a4410844178afa13f42bf87c30f461ee424c840b00de141c284850d0886111c005813501ca11ec05d8519082e2ac205dc18d01a202ec049449d989a2da462084590ba600442a68acb09fa2e1c0ff84e50a4a12743ed86df049e15d2272c4590932174c2a683c90f021dfc37287cf0dc21c7c3008443088e15742af85610cfe1a0409a8f70893b18043418c1c887f03b416f43dd812e0f7221dc5070a1a0b142b980cb0b8e10d21eec3dd00762e5a1eecc8116d231c4008854d18ca01bc21d8c4508ba102428585090a1a2a5454b8a9107b610fc1f983dd0ed110ee0ff8b96852b158462c4097802213d437c8097052a) (q (ReplayFast.packedGroup 6 0x43c132821304390996127821d972e064c5c141e183c22dec1828be283c30bcc1778b82816f02dc0c68b69177a07841d88bc308ba2ec20f0c0b7031a2dcc10e8b69177a15441408bc304ca174c0a58bb103c2232c7a24281816e06345b9821d0aa20de45d48253176207848354265816e06345b9821d0aa207fc02683c700962f0c1328ba904a619148378bb084cb2da45de8bc30ba61ac428581d70a1214341a5816311ce3c7447488e3117e18f418a83670c0a2eb45d2839911921f644668ff70e4619a41c0875307e616dc392421d843a0fa45e1421d83ba1adc1bc8ba9068e0b9c15d40b7809a04245d8854f03c20f643b886f3016e2dcc57283d520a502de05b8bc3021201345d881e10a9e0f643b586df02963c7431e865920422ea41298b72816f04245d881e10a9e0f643b687cf04ca2ef410e85d30502384c05b860485030c245d642659762142c28483cf1dea2e9410e81090a0e153c0f08b4d1e362f0c2e882f71e8a384c31e88b6843b142c28480df01ba2ef459d8ba483c3010c5b94109843a09940848305183a2d3422f8c28821309945a6821d009a0424620845b03c104265a6803f0aa2141c285845f1606042412a82770cb21cbc24a85651dad099610e803f009a012c28585090a1a0a04626830b08c231042278f1b01b600942e8853f080a30f41328af68503087401f80fd009a012c28585090a1a11a479383cf1dea113c78d8bfb01b600942e8853f05e610146368b0f04cb15440ff83c700a209dc39386dd0db61c8c1fa86e6843b08745c38469173d087610e8b4d1725042660680fd16063c84084421d88be116c2308c4d03c31bec62241099e3a09740a8863d0de1025e37380938eee1cba030c6a90a0e142c35b8f21012d01365c58afb0d521adc2a8825503c231540498c5f009a002c0848b2f00c2301c32e82690c8a261a026c5d3006a013418584610426408c396814b0f9e232c302409395f60954049818d02120de4134896a8127078462a809308be30e2049cafb04aa01345db8c0701262bec12a804d006a15448118305184107860f08b4d18bd07862858509079e3bd45f581e1043a11a461c421d95f60954823872d0f9e0bd401a804d043a1ca436f87270e8a17542a88acd009613f43028607177e190c31f8fe10bb61d4c3e085c90ae507865b4818c8213002c597818d0a0e14245b48c551872115c1198c58809b037c06e804d18aa17bc5f5409382960a0202ac33506e90136285850901b6037c22a8c548097158457d81e10ac2012c62f8055060e3082025c561051a0de4049865909ea00dc566855f0a42149c283850b09fa2d3424a8c550296117c06f83d90ed21dc43c787050de61114223810902da0994035806703d2013402586f708f50a362b0828d180d0aee3e48ba4851b07842b0805505f23082140c5070a16196424a41e183c213d213bc2550425099612a805483c3158413b81e108d2117c62f8b4d18a9078613b80410a4207842b0826518be19641ec87710e622d545f58317145615bc109805484cb09dc02080550a42149c13242778ac207842908527031a01545b483790086315462f845d04cb3d141ec856f1ed108ce0d684f283c31584603852103c223b457d823318aa13d406f845f057508ce1d88561180e2bec12e81e111da148462f8055006a084c39687cf046613d422e8c5484671484293826483c307840498233007e0152119c0550ac2301c129852104261cb43ac81e11e42024c57d81511e3a18f41b041e183ba1adc1a285630ac2301c290855b00aa094c0f0814b15f600d4109872f0aca2ed4033804904d208ca0f0c0fd00aa0784111c6a90a0e142c35b80978cba1252030c5091756018404b83b10d62075c111801118be15345c58c5117d62f3c0ff83c90baa160c390873115f609548234061812e0ec400580110ac2015462f8b2f00221ac40eb80610447163414b807d07320a02030c56117d60bd42848bab00c2149c2928bcf00ea30841c0828d04ee000c39d87270f75087e4d689af0986241204bc00b0022025c2b08b2f0022025c2b18561031a0f6c18a86b103ae0e6c7d783351769025e008821f031a0c5407683b10016088c5a0804507f22f0c092823f0a122eac63688ed18f20f2c2a881ff02962c3c01a804f00ce1bac37687470e5212341088325050a187c7e585d1012e2f6a1fcc3150d62075c19a83db07363eba111c223031a0c5419a8faf00161ac40eb839b07b60562111c18d02c6088a1fbc7470dd50f5611f825515c9088e008821f0aa2063418a80ed07621ac435481d707ee011408f81ad0d320f541428297013a093c1cd87f51f5e0b7c02483250a7e14c42d185c70ae61f1c3e687470e62088c10783e9860e2eb21eac18d07ee0ec41ea83e887ef002c0ac43e981da1ac435481d7008a047c0d6839b0d320b7c1eec53f0a6216aa1eac00b1f96056210fc18d11da0ec40058011162e2e7c5c9854d0ba6087c02a8fcb0a122eac5c78b770b06080c2a688ed1726174c1e587210e7e2ddc2848bab171e0c5435881d717060e6c7d7833516e6062e10182890315087e2848bab171e23b45c983cb062a1ac40eb829707362ddc7d782030b060c9419a8b730ac6090c14d87210dd2087a1d8c18d001600442848b6907622e4c58b8bab0df62e3c5c38b970a9e101c22b83d50ed2) (ReplayFast.packedGroup 6 0x26744e18907093a3e244e483e502f212e421b89c50d02041423648c189da3be245bc6cb0bf2135c32388b38d3a1a1203bc0770c8d22c63658518914b007c06448a19e9e144a44ec4d503da0d74365887501a63d3243ac10106ba1b2c3f48ffe833f07b4080808f033d0ac6158887510f20a9443d487590da0ac643a82b10556267243ac941054e251242fc2cb1d99200e0a38348833f0eb40cf46ef8fce1bba3fec13708f11d2e098813312b508160289025040a0192346c68d0e951bfe37f87728fdb0d8c191426186c609823f4c1c10a2d1f6e1658f130fb307441a447d382620cc23e1c4b7096205f478747c18d961eea0cbc101032d1eee0f78fe68f6f1b3428c47af898a2a0a39bc6cd0a210aee15d8736832f079c0cb81548f5b13cc34c47ab8dc214bc29685b68f53051411a477f8efe199a3d1c0510bae199a3cdc7910291172e36685cb0a311e564f384d713a51e3e07a81e28cff19fc393478d997e0a6c663478b830605ec2294781806a02ec0288ed88eff1f1c3a387728ef714bc29685c48ef3051c1a347778086084a370c2b50dc11db6021876c8dc31b844e647738ace2b5a3b6d00d08751c660b687191f75180615986008d1b2b2465282f31999056e2fc86c50e2e1fe4346415782b606f40ab4713820e3cda321c1c10335067e26d84450e26067a15bc643056e2732350c87f06a221f215ac6a1056a0aa443d476b91ae0d7454647698ebe335c1218cbc8ebf096c1208e028e6f37a46aa82f71b79190e3218e09056a21b2159c2b30e6e25ca3accca7048632e23a7cef300d51cce2b180cd0e6615ca3a5cac919751cfe31384f48e4b07bc39246a18d42223a392c62702621b2c3924737854a2822321c6431c1221d2392c5190f6a1c2c3a987e70662055417b86468e4336341b08d9c8e3f04142fe83128e371b0c2fc86468e2b1b0c382c62702623b1a380c6cb03de146237fc7370eee3b7a37cc7531fed1bde248848f06ed1bc61a889b28ddf189c32346e981da0b72373c1d901b1175e2eb80648dcb079c38a46e1933a0abc43c4681934617fc4e2441d883a3af2325c6270c9519fe06f86da8ccb0c540d7463f806e18fa321c2b112e50ade43c82b7128118fe0328ef30fad187e79685188c0b05dc1cc46018c0227322e5c7b70fa6172a300c941055a2672159c2a9056625122edc9a30bb326fc1d189d08b930cd42e0d06305b916de21485c48aff071c0e980d88afb0e6c7e7817f015915be0fa81ae8abf107477643d795ce0f5a2aec1f501b114ae3df87e50c8d14a61cb8399010a09fa293c20710050a3601a828c838b17740e24525969a2b7a28ac1ef1f1d13f60f78ece8063093401844f58d862c22273c1eb1fe913963638fb0850303d414041ff8aae07fa13bc55104ed12861e08afc807300e4523449d817a3e2a24dc16f1ec5123627f85148877155c21d43d582860f5205dc035017511ee124848c88ef04f457c42c380860b0a225c631089511ce1d38ff8888f07dc7cd444583d63aa21e2c3c50fd1110e2848eba8877010c1eb44159066216c1d38812880b2064152882087f3153c3eb43f58aae11940ff42599fd6092c12c8cb8824f1e4409343f38bca0c5c30d43318c4e0cc21f4cf511f66106a1eac225068d095e12b8fea878f07d406081e286c3118c2348d9885cf0d9c1b7822e85770aec17a82f31b210aee6b6830b1c750a3611e8bc100c50a060eb81d51f0a0b7a132c50d0186078a110c22104ca288408088d084cb041c08188ba8443226c4898105124108762e0854883ff010c45841e183e63d9404f80990272059a0a7c6cb1fb90536636889d17b5043e36581ef0f363fca084c30b05ee2dea05bc297015101561d88055170e15445a68c410212037c01f80b71656244460e40b780aa2e1c5a68c41016e00fc06f855103fe01340258af700a2043c37587270f8e4142087c04d00a214245d58c3d078e1b6c03a83db1795043649c8936816f01541278b8680ab153c087822100aa02dc1298b83162e002c01c818f0212037c17d8f00816f0154110810f0762153c084804101be0f643b887050e6208745c18b1705f6043202ac221029e0de40c680df021219640a68237021e02dc0f0831700a90786020854f07b21dc4382824f162e2e0c0f0810c829f2dfc127814d821e153c0a68043029e2c8c005810907b21dc439880e2829f0534021810f0a9e0de40c6810907b21dc4398814f01c62b620a7c14d0086153c0268379031a04241ec87710e62012c3b586df0ae6084402882b505890536087814d162d04360c7810c829b0134025854f001600e408483d90ed61b7c2ba85730d921dc437987690f1e1b7411080df0be613f45628ae100a21b9c82983e3058a16cc0a6814f08e63f7405987e50fda1c3c3df84a10bb2111a110c10f0a9e2d3459a800b007204241ec87710e62038c5c9421d85fe084a087c04d021e0ec40208109169a2c0c2a783d90ed61b7c025805104b610ea087c3b10212043c10e86fb172d08762848bab04422e3a087c265049e0104026854f02120f643b586df0eda1eb43b887310e0a012c28485750c7a2eac2ac810f03c2179430b867d0d2e0874108830516662bca10ecb8f172e087424c840709cd043e06f810d04260614087821c84cb0ec4171854f0212010406f83d90ee21c14398810d030a))) (q (q (ReplayFast.packedGroup 6 0x3cac3da864905af122c4e342a586ca275a083c107139506ee22485f0820f268c0838073156227142de85bf0b761a0435a82a506961bc45628f55133a208c4e182bf13fa152416b89bf0376110c4e489c1097a238a0ddc9bf0bfa27442ec84d30cc63c240dd8fac854b0a940398ab1138a041c34085fd09460c4a325c1f10a31128e41085bd0b76208c2a485bf0d6a04f41b4834513fa179416b864b08860ff43268e5e854b2ac44e28107054a207c189c9b30c4e230c4e042a5938a207c36585bd0b7e16ec34086af133a208441189c30a920a944e084d11186144431287b1138e1e1434d849d13910a9640f82a509a623d425185d8820f01cc55889c50d020c4c08389a2861f2c5427941078b7a16ec35786b5020e0d2c3788f55158a0f54411890708ee15243ba8ea70e2605ac4df4107820e241c2fe86cb0dde3caa083c5bd0b761abc35a813d06d20d1456282bf120e17f436581071e561ed4411874d0a921dd4187431393461b2c2fe881f1282241c79583130ddf1ed437789b2862717f436585bb0d021abc0838f2b0f6a2084411874d0fce3cbc12c8775049e0c4a40fc35b12811a2636185f70d1114ae361899d137e26cc1df86630c4e14aa40ec61b0f8b14e429f85c48f5b1a743e88f088937141424d86690f8919364e189c107ce2722039c073085e2ac20bfc5bb0d5e0b4c0bf40938262189c03b40739156273c4e580930c9a01cc55885bd0b7e16ec34086a7133a208441185490c1e358c474408d8d5e1a9c34c407380e6024c32688c501962acc34089cd1042208c4d185bf1e5e270c4e286cb03de17f4082808d138e1a6c4e484bd1ea21ed43d8870b0f321f9c3d2815502ae11bc3238259038204bc2a7869d04b6129c1f3863e8d371124221464d8126207434d80e10c991bfe1698f988c9b1b2c32689068d372acc34086b50dfe1b2c35786b5139a208c4838f2f0c1e0b3c2f88437138a1a6c795834b0f6a3b343cf8ff3138d1a6e48386af0d4e271434d8133138e11243d6481d918a20744d187251365207655986cb118a1a0435789cd1042208c4d189070b763cbc08087750c8613644e047758742128c4df46ff903a2b141b184048c9717647244529868a0d0c0a1823089470b5c294449f82ee2b7a1cfc69d070f1ecc3e8868482ff2b7c1cb80b382fe09fa049cab3139a1a042dd85aa80e721e44e788ab00e6272c158809313ce26ca049c8ab139607bc55989cd0b7e270c45887b10d9616bc7da83e5016613fc34086af0d6a2b1404988c5133a208c1df8f2f13be04ac0e881470dea271c0878437093e291a049c8ab13962acc4e6868101261ad456281ef11621ed43f386af1046268c79789df059e051c4e3810f029e05c621b8a8280e721e44e586cb03de0d2c27f82b1046e2acc34085af139a16fc4e180b31f6a22c43da87b10e161d4c3f3878508360e7c37f83bf1042208c4d98f2f0262189c7ea86490662192c32681550dea1efc81280dd00e60e1c251877502e11bfe0f788b10f6a1b2c40f881d13363cbc3dd86490dfd19364e28ad513650e7e1a582b106c6268c049c9cb15ca241c55989cd0d022b5c55989cd0b7e1b2c0f786af0b5e22c43da87990fce024c2ec89c5138604142fe864d1f6a271c1f283b5118210dc1cf846c812707bc45887b10f0a1ed43f3874d0d9626744e289c3016204142fe864d0e3e106c28a82590176024c8124ad78b761abc0bb8fcf0732082413f82d715ad2b9644e89c493cf1b2c4f34adf8b761abc1cc839b04160b4c13f8ad7804e3cba56ac1310d352b4e312901095a315042e24acd82d60e8477e44f583de13d2565c045023d2b260bb8ac785960e62562c20704160d0a479c3ad11e5190e0f38f510f6a1ecc385866d0c860552479c4db0bf223cc7a847979fe611b43cb879c8d13404433183a70fe61a223e2c7a70f892b0e35e86bb034604747fd81e2957f11cc1d3816b1f4d22ce36685f709a622cc5504311820a17f428a8fff04b20c4455ec12f156f00d476c80ba9567171c558c681155f161c2d3421d8b860872556c5190c921ed2555c309029d2a8e169839895431b0c2fb8646953f1af435d879102412a561d689069527041c0478d048c931f9c32485f31fb92a4608285fd00ed2a360228120950717cc2f84a53806e0812523c4b9139128de35386b506de183432e4a0f9042208c2a449fd84160f3c2f7854893cf3e7c3dd49df859e0d12324c629026e1abc35a879f0ea619224ebc2cf1ea91a6e0f781031e9e3caa326c133021e3f742308ffe8c9311e47718437057e17c212cc64d0d36192212bc25704b1275644682a7140d24ce3638932935f0db4134495b8192078a49cc1eb10cd230e36585fd09a2230a0ddc7f30376294a499c4d70a2124ae2fe85f91311244626b88f58d9617e447a490589a2134c4ee48f58a2223ce3da87b30fce1f44323869d1e1123c6040827e91d3272c4e189c1139207bc4588fb30939239e78784b8854b274450682a512ed239655585fd1469238e24d87878f0e1272470c1ef0262228246fc5ff145523762fc85f712a1234e7ce900a86570cac15148cd86ba253a465c24f04723302464c729041d2316455835d1345230e58085108f57096c120824d1b491a062e687aa89cb07bc27a85f70d3a13920cfc1f105c61b1c0cf84d71ea21ed43d887990f0a) (ReplayFast.packedGroup 6 0x1a6430789c70d36008445b4b1b964629ea588c6c9165d1e5e378810f15022254212877a832f01cc378810f14162c6c5888b2b0bea022c59b8101168e29ac1ae8a81052e29ec2fe84df090a2c7c0cb87970dca2c5474d4b478de2043c5058b1b0bea2c445958a810d9207b4597d06116470a945aa4b118de2043c5058b1b15022cb42fa887d14b62b4644382a5168d22161b18261044e1524167888494b7079c43348c182420c8238dc7e50e35225e1578a0d165e2cda44ac5870b451efe3df90110cc2296a442c12106391fae2418494837b21ec4428883093a222a087c5cd037a1bc40878eab00e623040528b0d013a04e435e86bb169106f60878b6706960db41b481bd165627e431381f10d9614643da87e70c8e17f4302d06114f506f60878b670de223041b4887f0c4e0db443e834b037a22544618896837b0da443f836d10fa0d2c36586af15a21fac3f287b90ea21edc0de8331057e0b04302888095a307cc353836910fe189c1b6887d06961abc38d86470be6224c34c82630d3606945b548c18de2043c58988c0918b0e8c52f48b78b0e16fe2d08548821f043c134440f87aa271a087c6f10bea07bc5b38eab00e60d2c2df80a5013a103c45887b50f661f9c3e88b7106c62c8c09d88b70b0e168434d82630a923ab4112810f005a112c50148b786c62cac04e834b0a1e1abc50688b7118a0e8c52f817715a23f3a45bc2af116e27fa207c0730b7e0274052834b0de217d40f78b671d561b2c35786a716e60d8c43e839f1012220c09d88b10f6a1ecc3f387830b42103c34c85f31fba222430d85e30769103e04586bd0d7612ec0d281ab09da103c0f1888b07ce1084442439f83de1b2c44988830bf2176426b839f16212dce37885f516ce1eec43f45bf96ce1bc42fa808b0b7e2dcc1b18b2b166e21d60f7889d10ea13645324b738b7e1bc45b385f516e31eec4fc45bf8de2022c5b385f516e20d8c43e81ef10ce16fc43a4b718de22c6c1bb48f38d962cdc4798a0c8f771b2c7b687ba96932d2478b8267003e149a5b5c6bd0d76291c7a4823496cf1bc42e68a0a96c712445404b618916280a5aac48514052d460538aca9697122c4444b49813a3dcc78b4b47890a22225a1c0f908a52cf643e889106ba218a4fcc9f914a11a863508890967304641914b37924a0abc4864b358d5e1ad4326c2cb0c9a0e62506ca8f055e2832599c35710fd27e615789f8833f21fc4498887033e219a597c19f14012cb6364888e965728a415789f2964721441578826963f280c4444a81963e2232501ca03055e2a0258fcb1f150d17d646b85f510c52c7e1578a069637271c589c013174d2c2e08a81ae96133dfc10742b98d862a2a02bc05705712a7e54f832091a7136c46942bd85960af2151c2a304d60a62332c1770cca0e62580c5590b452bf630782cf063d1e3e35e86bb01e21e3a57dc6bd0d76279c79c8af9810a279a29ec53d0a861712573c4c314cd2b9635786a709e61a64307844c95bf03bc0904ad782620cb2568cad1147f0cd413146e59452297c1d08924832f1b940e08133032e28fa56ac6cb150d2b4e060805c95a31abc1cc89e695670144548c0351db52a0e01a8ed90419291e02d870c913707ac0f7889a946f0f547f24a0f8a062b4a4f3c5910505273e7568262939307d405180d88c871b34321476b8ed628a2373c1c90dcd050e060814300b9271e131826906c61c324e1c2ef1c5926ce5478925074e297a4cdce491ae20bdc7154197832e04cc540494191aa079c491410f8d96043a378c5cd08521bc2488c69b0b8923d627184cf154923a635e86bb0d6a017424183cf1fd114ee29d8ad091831af435786bb0d4e2302386c6bd0d5e1aec353870c8b1f163c20048c5950e29ac4888a8e918309a413183690e19207e03d807903c51dd626c89788e1b3c6411a41138272044c01646f18d361bbe2c385c48d3715a413146819106230c44340ad834202b2326c1d1068901ce558843300e5192e02280ad0c93009409045d98d86135c7a842b590c60a9c45c407380e6173415a45bf89b2220a295c4d51141128e261816d0ffd126e26c8ef0862707c439f42d788da10dc1da42a5826618941ae8a90833f1b0c0f381030bee024a0b8c4d90a2d043e0f788b10f6a1f9c35786b5021e05c47ee417f86621d543a887b90e1a1f94246815508ce191a039c17f092601ca0bfc2d702fe10cc039817f054a16fc35786a70d6a22ac4e28313093628dc32e89a30c16274443c819f1381126e152807306d6126c24fc1311365126e152807306de268c082834b03de228426889c0862705fc2de85bb0d02283a16bc073091e272a152c17f03c310cc158417f95662732083c36904d101ce083849100e5041e4e789cb020e01cc55889c50d0205fa089c11302cd05fe36584ff0b7a16fc2dd86af0b5e1ad44ce88211046270c1df8549054a26cc3138313069605fc483849f023207844df88791f6a192c1f287b10f7e404433489d1118227220bfc6b5104216f42dd88230a920a944d9899d0b7e270c05e83bf0d9613540bf89bf02d61ffc09b82d686271ad441085bd0b76208c2a482a51366189c4ce83bf0b7e270c36584ff0d5e1a9c2d78313093e26fc25189d10c1e358c34c89c90976126c4e044a38bee14aa189c6b5104216f42dd88230a920a944d986cb120e)) (q (ReplayFast.packedGroup 6 0x220401086b508ee089c1b48ac514162a043658eab0b0e01cc4eb88b70a92224c2ac8b391272219c0b688d28043041c378805f1502282c4fc81c300422cac1a881f10d96146407287b505821d4c7718b608043017c010807306da097c386801d13ce0a62083c05f020e161c48880730042017c3788eab150207040cb89f91416070c595835103e2161c2e182590b42024c2a48b610d962ab212cc35104b1065e357819704123f3a12cc1f111e5070e3788a0b13f2189c54081c110fa1a8434041c1935e017a0dec73509e1053e365861f029d05be07283a30cc605bc302419f866207041c441978d5e1aec35a81f302ee3f3c0d7839904f2045c0888f730272065c7e8419d90ce0e840b58713110d066e378805f110221f45408a0b0746198c0cd87f31e12134c443419b91021b2c27f85af202218945a5419780b2031c23b87c505b9023e0f8808e82df17dc2698fac82af137453c408f811e126a049c209053101de40383b480bf173401086f100e601dc50585f5012605bc0ab81ed046e1ad436588b10f6a1ec43cc87e70f4a065c595835d0336214c4278a6b14f617f408288c309a209647ff85150d3a188c237846d038204b4097805f0a9e10dc2b984430f8e2a1436d83ef094d066e1ae81ed11621ed43cc86cb055e41844ff85fd020a0a942688fff140611b409584370905065e75582990412066c5a3416f81261bc42fa8a0b02de065c595819d141a1b0c0f68b1a833b2cac0f68b111415065e03b816f03ee01cc01086bd0d76067414c8587032e0a0c57c801d004a02040f18485029105be37880770bea024c5058a8102de28340cf8b2b0ed606f446284e514f506f603b819f0d5e05dc1cc89cf04d1067e378807300422a040cf82990b0e0a0c00e89c6833f01dc37885f514161abc5648b4682df07b450688b10f6a1ecc3f387d1033e2cac1ae816e833f07b445887b30fa21ed43f387b1055e1b2c27f86af0b5e172c3dd89f9159227ec808864102df22cc830409380e601dc01086f1033e024c0abca8103ee3f1427781b515f20a62049c6f111061bc4353807300ee00845058093167a067c13088810bea2cb443e872513f207bc14282370d5e16bc35a88b10f6221ec405874102ae06dc34c8e5b01fa12941a48fff042e070c151415783de22c43d887a50e821ed43f38799097613b40de8887111617f4082846f118605bc33482591ffe055c2a784a7038604bc1c083ed065509862fa8b2d10fa0a1411b86af02ee0e6415f81bd83de22c43da87e70e9a0c44443419f804201dc3788a0b01262cf40cf8a81088e21f4449888b0cc217e4596888309961a143fc8765084a06f20cfc87d073e17d2049c6f100e601dc2fa8eab1416008414c82090126066c4fc87bb150207dc7e284ef15f206d20cdc6bd0d5e1aec353836315fa22dc78c8260812701dc37885f51416024c540819b033b07dc03980210b0e0a6435e86af0d760d8c564828315f202040f18763063e0cf4130419b8de201dc50585f50042024c540844703ee224c59685af13f22ccc1de8627032e221c4458aa10a021efc3f241978d5e1994134409381262d1a0adc5311129024e35a8363081d01de04980210de201cc5058eab0bea01dc0cb815b1656066c0918a7b166e067c080819d14d5067e44e8a8083371bc42fa807700e600840498eab032e056c5958b370202066c0919061055e27fc0cec08f09be146c681419b8202282c364835d150214540698874832f1bc42fa80771416024c01081971656066c50685f9166e048c30c8a7b152629aa0cdca0b16560abc5068b370bf2048c30c9061152627fa0cbc363166a065c50689b3166e297c3788a0b03da1b0c504819f0eba1c5c0cd84e314d5066e0b5819d14d5065e1b18b3503da1bc450585af0d920abc5068b3713f64184270810302d60e9c55f819b057e1c447668a0f163d01de37880730042024c755807702b6065a0abc5fd0e161d343f3815502ae1c7c55e8258832f17d443e8a5b14162cb456888670202296c5058b2d1502221c26a8f2b0bfa0a943da88890f320b5a0adc6b506c60a645628b350b0e16841418015004a221203bc6f10bea282c0498893032e2cf443e888f0bf2296c596886702020eb434d815b033607040aa80770f5a1c220cbc6f110ce1bc41b18b35110205b452d8a0b165a05ac43d8197033e1d7438b869b0335067e0b58663077616bc35a847307160afc14e8ecd068a2c7c09585030c4a3b1a0cbc6f10206221a0b6c867074e2202049cb550de2282c2fa89f9032e024c0f6813106ae1abc59b8a6b14f6023c26f810302aa1c1c38487510cda1f4c7ca82bf02d205ac1cc8a5e81272cdc15786c903da04c41ab86af0d4e067c4ff9061011e137c081815501261c242f9866d0d323e54274816d1409067e1ab8896832f1bc45aa8a0b165a27e42fa835716c6067c4338a5b02620d5c1de86af0d4e221c081815501261c1c2f987510d323f84274829f032e222c28086f496c71bc443d4b558de22d265058a810bea2d1e3dd89f8965f183c19049f993f221fa591c3a10746249a010c5cd004120762718a8a8f2f09a419c82628d37220c2718866832f222c0b68866821f1f143bd861a80431bc4010810f16c5008608786f100e61abc35381971d562a043cb84ef0d32168401084251039008635786a709de) (ReplayFast.packedGroup 6 0x32c1268eda812b02543eb43f180a231620bec28f185903ee0be80fa86a3154412a80bb1efe0fc20cfc3510582189c331871b0ea21d6c0cf477989b607ac7d6476d8f4e1e723aec10503de0552274c1f5014606d2094c4e9025106060c0875c8ed7060c33c83988ecb07240d7475f8a6a151c30a475d82fa00b23acc66f09711d3e0c18f5c8cef19cc33b85488807162c2014087810e100a324c0150c911d3629b85a68e83007c09047258e6202ea13dc55704f51c7e3668f508e270f0c31786be8e23165c7ad42738112242a00bc01704e51c2675282348e0f3e1416d46ff8bee237a2f3c5eb0bce1afa318c6310d7e17ac24146f188b2377a35ec45d1bd91aee54e8a2f0bf22a6a350d0250f26199a34ec5e10bbe1afa34dc39901f619e433a844c8bff1b1c26985ff0cc63b7428845bf8c5a18ac2a4406b8b3216fa034c36f04d10006035800100d11a0633289728c0b18144434281850236e2311c92b0c4519a6595887c8ccb2514157886c8c83115c2318e9c8c4728ac4c385ff132d187e1d18a58862f0c5c74646098396074c051856f161604747fd413d827a0df2277c0550021018e069829109de018a303c089209a3f8c01645c391f22b6c4bb45b78d9a1b1c54743ed87da25c22c8c46909c90e2e2c8838a88db06b423642b98d960ae22d7c6c915a9163e1ab87d28abf19e437f44fd8b723d7a13bc03504ed112e31c877882830504225446f880a209a230cf1f09da2b7a11fc23f062d113e26684d915690ede2ab8043076d0fa62308d38862f3a7422f8d9c8547140c685423f88ba11a4151823f1b290a96151846f1ab90a8e22e84691aad066e2a9804108d21f7c304406d886610c403641078ad208ba036c587020e01b2097ca4f06a62352083c42907160972036c55f00da041c35786b50852066c2bf86e7053204bc75e82a30c1e1a5c25b87eb1e3e2d0c18e42a380da066c378855f020e04bc35a86e70b0e10a41c583470fc61abc35383230d3203f425d8959115223844b8412f83f21b9c04980d91e6602fc060811b054a044a096c3b5092901b62af81070d5e1a9c2bf86e701260a642148ebd00da184434c8489054a1f1422781f5054501b62c381070abe0a64214838b01261b9c2bf86af0d4e163c18b83150d3233e42b784bb054a16dc2e2855b07161bc42d786b503ca07e41bd87db050601b44a288a911f225cc40d881712be25c44b483bf02d61b3405e83e90ffe13f4096812f1edd16de06c8afb05a2011c7fd458f820e1b9c2bf86f10d6a3c4c1a4837b03f22bea197c55100a20cba295c1eb020614aa2afc6f10c0114f60f788a08a771dec55745159b6e36ac22e8db08a07373c2048dd288ef3cfc487438988c6115c67941078866041a16bc1391e6509763d588cb0eb1041e55880a101360b5c083861104ba0a9421480d501ae10c41c4853d092a04e423b438b8ad2171216bcab1052e028c04d80a1050a161c37882e301961abc21480d501ae10c42af825d054a1f141c481070c221a5c18d87c315ca12540a582d70716140c65b8cb1196a40746594503849e25143c6896912ce0f9c4b742d78f560b5c788896a85af00d416b84ef8fe20832083cab104ba041a272c2c70aae010c7c94245848a0dea1eac5531be90eee6db84691a950e7e1568826859b35cc6be845d1aed037e06f845f1c2509762b4825c820f041c05180a109260b340cec323033a0c7a166c0a10146124c35786a7052e123c34c84f3162a026c1b3825d0a72170c2c782cd01aa035c54f42cd85c203d41cf425d8b0e16da083c2a50146026c050810706460c7c076820b1eb23fec090813900b9041e35786a7052e1a64051825d03f212441b2842902c613cc3e2832101aa2c54083425d8146026c05086f10d6a0eec1bd813b07aa0b340a18f5884a70c8c122c335064108ee122823b1972329c1238cac84770974129823b198109762728cd6848b1d7c12e824504a23692272c23f1979129e11f8ee8894b00dc75f449b893611a422f8e62893739542308e4e88ef2b4c089447388e6327464f845d194911ce239846908be33ca239cce908c2338a237c45f1bdd0cf611e833c88db011456f444f873e239c27944478ba6181a207cddf1aa611846f243f583d63daa1f7c2ad11710fb654382ad140d0f5618f834906f50eee014820b11810e7e34b84f3097203bc07c8320871314f41c4438b997233d46738cef1946101c1fa428d809e0a321c4c5ad11d10cf6027832f806a3b64109432b8fae00dc3a743118bde2d0a16bc03500d5038607088aa854b10a429d42a3835e0454561429d91362502130c0f3089d09666c9845d1b15070e2ab876c8383189c197419d81da04820cdc6a70d6a065e308865c82df0d8c56281470ef2277c47740b39e6202cc789416d81160a62083c78f05c103961708320811f1114751838a80af159c02b405f8ef62252010c05f092217342c3805f0de201cc35a8a0b1d562a04365810700420da423b813d1eaa0f5456282270b8a05b40e08b2b02de22dc2f2819701ca2cdc0b583a1011e40cc535416f96562a040f88a0b02de28320b6c5870042017c35a8477044e17141b48ac507aa3d5409e81070de2282c5408eab00e622040b6819b10fa224c45b85e5033a065e35e86af0d761a9c0f98f170d32045c3fa81a31da105b6378805f020e))))) (q (q (q (ReplayFast.packedGroup 6 0x17342e7869c8dfb119422f8e608deb18b42b646cb8992138426a8ac08d170e9c51641e983d607a4446439d8416082433c839c8d13136c34546818fbe1a02342c4b9096619bc27d46619142328211fcd610fc2090c11f44398c5210e22eec4d51599065e3678196893b1e1424e45b98c5e0d1a0bfc1ef0d96189c098817e8a8b117474844758c4e11d2299ce4d1a5113d6735845d1ce913ae3568698892f3a2469e840b1d0111d61ab84f4830f14140c3443988721ff2235cd3b1a8611746a4441b86b20d7c51543cf8afe15ba0c3c5b9030d039e2ee80e6879b102473943a58e9e13ca1a1ce3d1a42102471c432983ae1afa164c5570eed071e317834281cf039c1c082c90e7a3c0a0ccc177072904de2ab900e80c70b2c1a183410d5a1bf2015c5570421009e24c8b18804712fc471401b874a00ac0118027003610a419484eb109a13fc031885d10520efc1e683cf107a16e405e853310921d3c22188e5092e20d440a84bb108605a40e381eb0a261ed43d887b30f321e1437a866d083610643af882d0a8a21140998475026e2044418873901fa0664204846a8a8b0f3c1da848b0f0d14ce275883d109a0e9441484bf093a1e143d884330e6e2152275c431074b0e947554497879a0f3c3ac43a580c621742cf889a80c720e403188550d12205441483a5113a21242998544874b13ac33e83a5092e13c22a2c4eb12662132299c7b10f0a1274213883c874b13ac426883909ae1b1c34488150cc20f341e788490e9e20d442185331ea23c143d983a507461f44411882d0d0a17cc2fb88590a8a06b44594545804e09b2299c4eb109a018c42a81f108662032031c67d0b8e018a275c67d00c61a2440a8843107213ac424867d0a8a14cc1e683cf085620f41f38485091e211442c8615087217dc74a4787906204c44084661879a0f3c33186608d131eac46087ab0cfa018c215883d0f0e210c1e783cd0e9e20d441485b90a0a20e427188cb0d111eae33e8063084e21340f586c71072138c41483cd079e20f47a887b10f661e143e8849d10921d3c45c88348f0f212441c84e310520f9c3c387d48e3b1eb43d543bd82620ef438e8fbc91cb0f341e78a1a91bf35240698cf691970f3c313862510620ed442248c585960c7a275c4eb11392306247885891730e9c8054661906a19843a78848916f07440e481b291671514015832306420d9c17048b19d32117c6cc48a188b6115c64e489d82f23eaa44dc80d10460a9c41448979e2619c418c869880770b2c01d488f82e604540d9488b8bd61132444c1f31fa1221644283070f5522164428d5d05e23532442c2ef06123702440c6950d221afa43dc9ff0556220a43ac1f110d9114e2f3845290cf12fc26c84d11269214e255867a909f10342048c629083135c268898889fb251427e896890370d3c4ac45878b0e162435f481789a625fa405c81f12b50f7e29683de870b155c1c248038a5e41523ffca5111ae0d3c51447f78bc6114a3fac3ad14c51fce50082ad14f51f9650082ab110d1f863f08da10486378a3f0c24f0472382a3efc7dd14120aac44747db818602fc20047d78aa6153c73447d38baa0b223dfc09d0c9109be2ab826e8f771a5c580435586aa2852220c63910050f2e02883cb0dba1b6c22090248f5b0bd4183830b1ad51eae3d582f3060a38d23d5cd8705da35ba311c2e30c451e9e73c84691cd51e9633c8ac68e33133c38c407780ee3b323cec52f0a7e18723c0c2550f011e6e4898b2312391e4e14d80cc8e2b079c38a478f89de1a723c6c50b1f191dce7c282e08ebf137c566475b8a62168a3a8c6990e3715642d3470f83ea06ca1fbc0510482159c03283f71f7d1c0e1de81310e1d1bfe52680048dfb07441cc46bb8c660d1c1a482cf06f916c633a8aa28b57013c2a0c54f0589126e2969070833f0e8c0cf42cd89360b321f8c6bb0dfe23921eac31107690ca641c8837005909c63cd81e284bf150c29a85aa8437259c4ff82ad14d508063af831e81bb155c2a88e528123153c1ea406f8a8614d42d140638a8214cc2d1403b8c5e0d1201ccc1b007240d45e483f10512267201ccc1b07822e1412f83f10b1a0a5c1418b29065200e4171830705da40c201ccb85007600940028239050a0834393872f0e061bf401c8be501ba01bc0c2864902962bd4027806280df2e1401d83c107e2413461d806f04e2024206ec3c107e2413461d806f0792001410081cd07862d64706818f01ba1b6c10d891a80730f041e1903b0b621c6c61f8c4b00722d62194c25f07e20a5c5948285000a2e1411c803b1836300417c820d0e5e1bf41e083f1209a30ec03783c304e202440c2819518861d445f283270fc20ca23a8c6b3078207541e1903b09722102194c00507860afc1938a1517422952138c0d315e9097e0028b8504720a1460d8217078209c45e4858d052e0a0c59487510652097c4a24751839a2d64706818f12190ca6012871b06522f9238dc3c107860c5416c43299652001411c803b05da083439387470ee630da138c005170a08e414283c1078609ac14c808b017201c45f2838105da27dc4f8832718020c6c62585550baa083c393873b0e8a0ca413843f18fee00120dfc929153a136c54c417d972e31141f885c7160e155c0be8011037e012c82080ba87e32c1c1f88557008605f4283850d086a) (q (ReplayFast.packedGroup 6 0x2d1417d8b8288ab0d3c52741b1836230d41768bfa83630bd41838be2821314242858109167606c45b244178ba617545c988ed16f500fe01f84a687fb105c5a2435d94da233c1ae8a1c85e725fc260897a817702ec17983fd097a29921fec0bb0a122a5c05d8509076312f453342f38a0e29a214ac29509a612f45534295953a130454b42438986136c55341b198f20c2c5c9410982122dbc5a282f5169d04260848bfb05e62e7a0accae7125a12f4494414d8a7e14c42d340bb964202ec25d86b10d52141c286814d0816101c0ac843501962bdc0d88bcb0b1a0a5c3a885a8836300441218b86829b02ec283850d187a1034598843501962bfc0a683db17a105360088243171d02ee05d850d0a1206c41fe8c3d017606c40a6404d809e0144026414d8022153c286850907fa012c2e38b8f049e010c2b987cb0f9a1dbc39883d90ece119423183b10299090e01a82870ece1e043938455009902ee008804b080e171c57b8b87049a15442b987cd0e620a5405d41b18b1a162c29b853f0a861014199850704862f442bd81b101fa0ec45c78c2518da0a1c34189ee8af7142426b84bf142627ac15384331131075e0098ae8836312ec0e781d7036614dc2a1853f066610142c582430b1a2f440d88433015506c625d8507039e075c2848b3100160a2c07e819103623f6c48442438816090c0ac44558e8e1e4a121c407079200442c685370a7e150c202850b0a122f2c10180750866090c00b802f008a11540c68af7170e310461c80510cfe1d9a24cc5d30baa31044768be68487101c2c68bcb040614dc29f8543080a0ccc2e385070a16142421980170152115400e8c410932090c62684ef0536284426b8a1284870f24008804b0a6e15ec2a685d30e461f1c2b98237049e090c1188da08bb318b4315840484bf298412f45bf8c521ff22d6c6130c1a0a7a029c55700861174029458f962a0b8223dcee50e9d04f609e8348864b02ec01a87270e5e1ca43a385650dbe11ec1928575204e019a2bcc1830f4915de0c186791ffa11441cc454983063de22a3c0890b2609fa29ac1770e1d149e0f98f23035d14962c78dda8a47031c0164521813e15ba280c099013e04e205bc0a5013a0a8203ec07d016d13e60989000815b01ec05644e78d6a1a9c32e44cf8af214842bb44398eda10e200dc01b0c0d01ae00d806a88df006c33b418180360602227c01b1ddd05d600d8174885b006c304442b803616fa20ac01b1ec1101600d871085af006c16b416f803605ba16ac01b05a90ef600d8a368227006c089421d803608721cfc01b1ff50e7600d8fe48707006c7b9437f80363d62199c01b1e810cc600d8f2e865f006c2934329803620020dcc01b037102be00d80ae8557006c75a413b803604ea09cc01b02710a8600d85ac805b006c016429f8036152213dc44106f5097e0028b99048e2df20f5c1d50651061e0f58186843307ac2ee420f800a1e3a106c04304f508063ee86648057010c015403b86ce00ea0cfc72b0dfd02462ab8090830f1b1c469417384aa2ada0b6c5e30a49047e26f844e81630954197409382e62c2a014c4ed09d10066380835702aa1ed2001c7ab104e10143d580030b3e20641cf88508007000c142825e800705b4105820910b62084001809310660e741ca87ad0e7a211c0b4882f102614040588b0d00320db41b7880f10ae079c36187188033204c4138029040e0064415818706e2203c08f81e702020ef414f8d5e8163132c41b40938416081c049882f0162061c1b581c6830f20ac42d88270a8e14d4103820910ae185c2fc8e070536389a058c20b040e20bc1b181c70401024e0588093058220ac1b78b0c8163209c10582070412385414d8df88127216c1058857033e20ac100885b033e20ac049836d101e02c40f681e71012028c40940b190b61b0c049808b0162202405188371fe2204a058c85b016201bc106883681631b0c33187f90d0e17dc41f40039042024c42d816d104e0efc0018833082a198c1d180a300de20ac4048b0d106e02c41a5836d06de0d8c4078857105e04c40f686c30c4e08343aa833306620a841c18705030e13fc41d842b109508360f687b90bb210bc425400390b605b411b8827077e082c104837f073a0e5c1ca87ad0e7a2eac423865f02d220bc4098501099e0eb441584f900060a8414d829f1c2e0c9c70d836d06de203c38a88568007082c10382091c22368c6fb85831e061cec393820f041a148c0018dfa82db209c202816d104e206440982ab0126028c404416d843205b40b5883282db08640c2841510b610b40b687f91066212c33186c70d1105b638b8219030a105442d842d08de0824425816d09cd10b6413840510b6086441987d10ebe10b23e8c1e70922203a216c8371fe21b0c24788568433216c1058209072a05dc4098827041608241ca817710321eb44178219073a208442384cf05320e744238827040e2eac27c8e1105560ab44048851085a20dc1f3883a8f5b082c1038209072e0e5435687d88f57081c131476d8eda1fba3cccd0b051636a23c3c2870522347238cc2090532022c38c47779cf2375c17a8e328ebf022c049475981460a6239ec20b041206622c7c2f71b750e760c1839c82ab189c098870b0ea61f9c0aa858f0c8e03f47f745678c9e195435f40d180a2159c12080d08e73) (ReplayFast.packedGroup 6 0x1941fc83c507d604cc153840713aa209429e80ff0db502ee14282b1020a09dc14482930dc217342e785c7046e34546838c890a8e3f242c68d11004a021413e80bb1a1e34342b08051006e153c33387c70f961b742b2876f07c20f8c03283f908e20a9c1f38a051e1e1d3a13bc10504ee0f6c6d482031bb20a1415886e1046e171c213801720ba374c1e4858300ea32bc6e88dcf0ac2014401b854f0cce1f1c36e872307c617441e5847105173c3c6ea428785361dfa13bc285020a342c1458da90a8e32bc069850311050416261829107b6041421880cb094e08dc143828f069638946628551006a388402885610162081403286f30ee21f342ba86670c4a0aa450389ff11860f1470f410587b60a14370842f084e171c2538237050e0a3c1a58e25198a41742a880351c46388402885610cce1f1c3e587cd0dba15943b7873107c6414c13b813313aa331401a8e250aa2387c21d83d9080e041429e4291894e0a3c26182850f0e3f242c6801d010a09f413182910866250c2d4852d159e3c4a148c28f052234d464684a70aa208dc26182850dc2171c69886670f961f343b7873104ee0b8c1478291191a00d43c382851f9202140408025002a34d42a88b251a5e088c15a83d9020a049467e4507809e158c3ab44ef850a250a257c3031bb5129e25384ae898709a425384c28363019c11a40a9836202a2261c269095d12c6033829e895f0a1415844a788660aca252c46f09611286078814889331acc25b445382120b7220bc4af03d50ffe23784b6862725544a8831312950ff658a8310878f1c742928d50877b016c02c803281f303e42f783b8876f00940924127824e06840194027880e009a1bccc3305ea2f8212cc25906f2365c2318d8886f3115c22c8d8e84b309646cd432f810a00ca186c663074e1de217bc30b0b210b261b183bc85573ae44a7400b80161ce2138c00b0acd09be005870684c3002c40542518016161a125c00b08a5091e0058888847b002c4404233801609c2111c00b0ff5078e005877283bb002c13041cf801618c20d8c00b103d066e00585e6831b002c34e418980161c220bec00b0e25049e005812682cf002c1e3415180161282084c00b1f0903ce0058fd081bf002c07940bb80163e1a033c00b1e310156005832e80a7002c155404d80161e42025c00b0d7d00ce00581e280230d2c12b400d99da33842068c9080170044026800d0016092c0088af70096003401983b704de102403383ff15fd01360268ad88023012c005800d04a200d41a5803300220b24397856500a6088c0a5905318bd014e019800b001a094413785090a0e02ec0be84f10cfa012c1a586a90d6e014c234805502962d7202ac03305921cbc2b2803520a631545b48b5e8023142428380bb02fa13c433e804b0016003412880350066313424c855504261cb43e786030c8a0042029c5d300a5012e05d86fb02f90036570800b0466054406f8010801704245c3804b02122c5c57080550066003431e865900162e7c20b8469094900360848055002200345a280df0296066a084c04b00aa02ec0be810902ce003445e4109809602ec0be810901fa22f2084c1090097012c026caf703122b740268ae100662bcc0c6872f051e0b1a0c6c0430ede3fb2026c46908be2c3c5a68b0280970154008804b0066141c285804d0312130c0c6819b04aa125431e8ee883372e1c01980bb02fa141c2858509092a13c431e86590cfa066c5cf404d8022013402a80330296058c261818d01be0954761827681bf00cc5c3854f01be2e4c5a688ed173e0bdc5bd4061806a3ba202ac1b1180603f4008805500c106c65bf8aef0a0e142c5a98167092a052c60181b1183200cc00884ef047a09da0d8cb69181a00cc22e826f04aa00420b3c63d006a00cc008804b04aa3ba2033cb0f1606117457b4055839e07740b3805500962d34283850b0082153c0338aef1606091c22f81b10929019e02081cf03ba059c02585070a16013412484950c7a3c1c3e585650ede019c1e2815108be3032115c22b00590bde2a9850c85df14e430d423d8fe208f20d8c63d1f460f62019c1b105c602ec0be803315e62b84575830515ba03b4815810980162b62019c2f709de0044177803302120de40c6410985ee042417785070a160c146148659092a052c11e830d183900ce00882f709de0924026810905de141c2858b93046600cc32c84950296019c5c3830d8de6117c3b883c485ef0bdc5cf8c35060a06c45fd8b6f01da0b8c05d817d2056002c5a042f785ee0c3211ec035009e08f4033430d97060c2c5ab82ef05c602ec0be800b164e06b47d242f7817605f41838309168a002c58b81ad07f9042621b8b4d16d20422177c30d05de30645ff830716fd0bbe18681b117be077435b84ef042e0d1c3e484a6836306c417782ed046702ec0be85070a1206340058233162d06c618682e303620bdc5ff8c35017641dc0be45438bea041430241b1857e06c21fec30d05c60ff409141b18a8606c45c1454396ae0c341bc8bfe831302ec0c4817c861b150c277830d0696129a186c34b0d6e077410b8347061a150e2a18b9f05fa2e0a2a1c30105f230d2186c34b0f920c345bd82e51705143617b8d648987130c020803715b9130e5ad803315ed129e25384c316a60be45ab44c385fe0c145ff44a796fe))) (q (q (ReplayFast.packedGroup 6 0xa4622882908f5b01cc11e479d8f3a2c021adc35b115223344ba47ab9c9a34923d2c5a1067d1e8e31589708f330d7c4bb44658cf20f8a1b0c72106c2119474f47958d9e0cfa3c9c6cf0d31142e1e1850a8b27164c141876b04e51e462cc83eb0f191d363a689248f1f13bc24a478d80da08f21d9c38d07660b823c3c7f312d51dfe0bb87048eb709cc3b5904c8caf25ac525835311a11956327865504a22c02322c6570c89023e480898f132e023c4b2474d91f20ab448646c99d1a119c74445918ab21a4c2c8469f88821252343c52d0e9914fe29f875a8c6f0cd40848330881718dc3438de108163432343c4070812344a31bcd111bba10346f543a98c6618dc202406184aa01820bfc35702fd0e9e1d483a684871364121416f8c7205ba106c051041917b62f6868680cf085c0334095806e025234dc6c90d3d17fe0bd869a81a3014406843a3874617fa399c2490e650b5610582d4873b2b141ce477d80a2270201fc563007d0cc62ce800306611de626e893e8eeb143c40e89368ee721ec4b34087860a0c1c6be401b8b26021c00d47718fca25aa0b5c16b1f79174618382f11b7d055e545815714d10e0e001838307ad14262e882070681116e22d85091d0d1db653f83ad12410cc620283310ad910565628414804727cc50c8a25144e008c50f40579c32392c02b8dfc8ebf03d401945f994da17e4537475792c6260c4c08949004626123aac1cf08091d46001839e8e7b1b5432e4739817e0a0a395c42d13911c8e75e82988cc7198c46d471d9246289c1d08a5c8e330b441ca47178816003238ac64904d90eae03883aa8d171a2c50c471396461fd2383c70719b516c682685b11e4912960cd84a481ef03dc1bf471189a629ba384c1ef119d1c1604282828a073a2c2818f3d04b1143e2878fd70e091c0626887008e0f39dc6eb83511ce1092e06f824a8e0b06fc380c4d309aa24c237fc25b049a37c2363c039109e01c21c3c6c7070e3d4237dc4d70de7134453f43338b361b4419980af0f19015e14d80568bab1b4410b8005040e1752277c4ef00951bae4d183a7952a27420c3c3a7030d1b6e7bf802a8d7f07e435bc3bd046116f604c809f005907ae0bc81ea895712ac278444f828a113a159c00305660c8a2bdc115023a00b20f5c1d503d605dc2bd45bb8b7616f42d684e68d63085c1178067800a019a354c5250de91a9e482879485670474159449983aa126234ecdd719b6095473b46898752244a328c17504650bce179897c86bf135c1af46458ca21912343c39101ea0b82341c39b02f6114c1cb467f8cf2239a33bc1490065021e0c080868ceb0094487466586423d1c170466392ee0d4c52a464584a216b231ac04d024113260ac8aa515321324497415990ce0562313c62b0c4e25f2318c4df11fd18ae31588fb09a223f2315c4d50ee9189e4c684cd11fd106e0c6861486bf138c47f435b88360d7c1ad88d886bf0d7c515461d8c6a15b21afc35f1175185e1e0803285573ae41554613897a24f22c1c551006a160a304c13b02720dea303c0490461141e12485068c0714b429c86148b0709543d1435587820e342c142ab85560d5451545e7828e18e41658348822707e40898f328bab089c2ea43af875e28b21d5c18d02120c821d4c3a90756249a2eec38f03c517562ca859b015e142a2e9c39f0ab917461f583448b4f04c48228fe086270c4c4ab411b887635e2089c11b0225164612885a6815b0114056444f8132113a2c3c14d05b9160e01980f108a515ee128867a8acf1564005861c829300740a4456183363c3a2a9c1cd03be0362292c3bd0459145606b80d5006514363e1844c8a170fac025446988d237842338de488d311942348df28a13119412c450384b211a47454455944e115446a429f8b1219d414f44ef8f1a18d414f44c3911a21fc44887c110c506ee23781ba8963117c2348d44894f066c230c0df1e1d10f667f8d0508ba340221dc43b08ca119c72a443b9ca211a473343f988c635e21f5c6370c660a7a0a4c02502910f9e111837707c7194c32d804a87c3096c13e43d9810203221ebc1f3035d0f2e3228e6e879300dc2a787a287771b542d6833f8856197215ac15d02c200ca159c115073d0aa62258494854f15b40574293842e0014084833f04a20a7a148c68509e50a3e10b8005006604ec0c4428b8d5a1a8c32e428983560694019427782a23b9c2784245848a0df2101c2d100590416724830b1ae103fe07684528177166c368800b0d1e12c205acf7f099d01d6127824d19b90196349818c804f36a46eb8dd31b7637546ed8463004e1df405a405184ee0f6c0828065051232a426180bb050a129c6d68051085241746d78db5046e10cc0a685a9019603fc2a782c50c7e101c6d98697077614540b1804508c101961428277094e08dc05d842920ba10cc0a683db019604146ec8caf1b52374c10183c900ea37446e780510a9e00dc10282c500ca11c437586db01b610f4145427d8a9e0f5a13bc10504fa0a1405d84330b520acc13b826284fb1e6414482931a0d09de26182851f921634277801d04fa14b456780b281ff373c1448daa817709dc144810509860d2c14286e1084e10bc05d83db20ba36d46548daf1b5a36ac2b0805107920a1437085c7056208dc01b854f0cce1f1c3e586dd0aca1dbc1f083e320a6) (ReplayFast.packedGroup 6 0x1dde53b8a0114b2238c5384305878616843c8427b862a046413d411f823e102c34e8305070a362a378c0030b4202bc34c469f9b9e38bc17a8e6e854f000c2d082a687631a7c26883b087e30fc4378411f82b2047a153c6990d5e0a9a3bac793091219bc4454555812215542a88e8c8ed3003c3c08e0e8de3376c0e18e6e896b12d435ec1bf0d39125e4338660887b324c8128d408873131421c42c78d7a10f4378421588160b0c16382150aa2125a39dceff0d7a095439941ff8cfe07fa0cdc19b1e291a7634e8dd7070a39aa073ccf11996336c66480e719d91906320873a8e8338dc7148e8301ce39fa270c74109c2137c4bf47419206137447d46f18de2379239dce8508b23a3235ecdf30d7a378239ac5c30e0d1cce74f8e8908ba3a6227ac4f51cf10e261c48ce308b233a2260ca3d098228e2398ca39097e28ba30fc61f14fd1c9651d891709b228ba25ec4bd09a6290a25cc4b9146212f451944c982b2047c26445278d4a149a1cbcb1506220e5a388c71109a2135448a47119232137c5194397872e0e542f5878a8db71e9c6c1469f8f5e29a233fce891a8e102474b46618992131426f893a8c2f134438844b382f212ca2e8c69f06f516b649f84c71275159e0138dce837f1dd40df455f80261d02293c6ad0d6a13ba283c3150606096225cc4d1098a2902258c311162a201a1f4c3e90eed127658a8fb888af0bb418381c31c7110f623184571bdd0ff66ad83091be90fa62e88df305da38fa1e4c6ad0d6a1ae427743a98c2e0b7218bc0650c350c0e1fe903a85373edc39a41e1842e00140d581a5077a0782143c0ab023a02a60d380a883c306ac0d28260822f0c5c79d8d9508ba363203ec43311fa21c44c289891dc2258a02bc46f097100c602b849300ae000c0f0881b04ce0a6c181800300ae078440d829b04ce052c03e859f0c3208ec4a786231a5a395466c8dcd0fae00c203ec05703c20a1c08b84331036099c2e381ad0ed2167c03e87730e661dc426e8976850f206c0f0805700060a1c293433f92fa205c4bc430d887a12c41f48d3e85d72c542af8ebd05d507a60f4891e86070c0c15542eb83061dac168867e83c3099c175859f03c10c0e00183a91e690bae02b849104ce015c11d84fb12ee1244245842712e2259c4b58933061a1ec42bb894512de12744b442e9814e3a82154c2a906060bac6b542a99b0e0ba471a429b85520a6a186c8f912ee25c44af89750bee0c32197d03b0cf20c42020c041006e326a154c119050d0a6e08c8526850f029404e81391e2d09f6040832e838f0a5454c4057885e015a0c5c661193d02d60698ce480af000c02b86d504ce206c2ce859f0b2e0cfc0c580b5069a071c2f289f4816b015c40d859700061b542ce833f03161da42cf863d0b8e159c002803918262df405a820c8317000c2dd86f50b5903463b584f080af015c13382a90fc5015e2e387690316206c142827d01a20a1c66880571a490a1e2a7829b197a334c1438cc28537153c14d80d31a321c9468d429b806e153c1e485071bfd034666b8e031a56396470e80d301a109f60c5881b050a09f47298cd11a4a20546e280d302e509f60c5881b050a109c75e859f0b3a17343b48267000609f4299849509e213ec30e846f0e6a1124202427d8866171c43781c304fa034c656418b8ed2171c1ed842720ba206c142818b1bfa371470c80dd053620420c5c81d0a9e1b6c2b185730f8e1f3439d8731041a371c6d3818b1b851b6e2a78dff1b3e1b6c333481d9c06372c72e8e1d1c8e083477d818a9037099c0f0481390e6219443b818710d51cce4098e010536386a392c29b0e650906392866680af034c1208056887710cc3b943f9887635cc1fc8d7c84fb09f4695481992fa25fc47d818712c12056668804f1bf909f66458d25006e34642b18d2b04fa3492409ce511cca3354700854f0e6520467298cd10e6637f20dec47d03790bc617883091ad1203e58982308e4b1c943e64415814a027420a480d838e0d32405c19b089912a618f84a906451f6608a8054848333441208dfc869b0d343ec40c981920132404c0670d6d200e07882dc900310bc2d44501800614023fec24b00651fee1f583468fdf0ef42de47df81e20b821a9c04d15190d361a688bb06a628523eac0f5073504160828dc28d971fbc73587d5032234ba0adc1e302b60b82309c6cb09a6184a3b6c76d144107fe74481ff1be112d649084b514fd0ece1d98320881f19ac34c440388061f7c81c42a5854a103a08fc11f126d1fd63fa8a1c8ff30c1c1768e38878f22141e347f594de0eb448f47f383d606ba3f8c6cd0d8a2aea3f7c7ef1a76064c67f47ef832a063c6c547e58d261a3c28547e196021b64128476583a21d923efc5310b1d1f763a681030f0d1f6680a835986b222a23dcc3d509290fbe45483ef11ad1d7e219860081e303c43af4503886616a2233c5910b51116e219878d0b510966281825908ce116a194c68f00ce0ca23d5c94d0f722552156c2ad129d14ce72685330f56101c693435986b2206a3eacd51070a35fa2d2c55904a21a3c2d240e381c6093c836441780a2093c1c2424b882e092a390cef7100d185e07a80f10c2e0b6a1a6c359069a231a156ca29055a27ca364c6cf0cb90d8639083610d9106363e2818c8fa319643e4c80316011ee64ab818711ed)) (q (ReplayFast.packedGroup 6 0xb1465b84071965041e0c080e700460a640838217000a0f7c17386d9034e1d8c11a8321003a007c02c8b130806056c3cd86af1f9d069e10b800506761f8412941078532008c06fc1c101bd039e0118299020e098c12e81a70402022c038806d0146032c2cc85a105c6000c142842901aa035c82e823f06423cc459786590d2e1a3c34987e506f613bc0a586750f86189c0a780e70e82259c00087570dda3c441e888c8847f028404d80f106fe2b4c0a186090cd60f8a100c023034e0a640838263014602840b18adf062a0c6c03685a10006174432986f50be1069e0c0810780460a640018285042e00140f48107019601b406a80d7034e0c8412980f10cd60dfc1f1804900b60c0c2fe878706da08a424a806b0bd2120a0d3c0a3042e00140b18352820f0a6401181a71f22000c0f48107086907a634786930c1e15a2083c1c1042e00142cc85a100060c84129903b08862eac083836d06de125405b85270905070610b80050fb1069e01182991626029c06f8217000a000c0d381c10cb21a4c3d7849483830c8412982350e1a14e4170858f1e1a2eac0e9879a834f26bc1b2822c81bf029c0b18a8c80470a6401180df04c6028c340418184c61a0206fc2990046028c06f83df03020f7c29f879d0b9203da0c0c217000a01540d3816301d603bc00f8217000a0624118836b0259037e14c80230146168406f81811f22000c0c681c10cb211041bb41c1814603da0c6c33520c9060614c80230146085c0028055035a069c07780ed009a110c2d08217000a10d421081810cb20c5a0c0c6050cd20ec41f440df8926058c7c8821701be1a4c30d820f026b008434040df8d0219a41b49065078d008e01180df04c609740c0837d0cb213ec7d281348303058c27d879d026b25ac0f484e10db5037e14282990046037c3ce81810b8a2c5427b81e9008a2b2c09a80eb07290606011853f07be172414280230f3a3e941e384fb08261af20acc3b901ef0f1c33440df82ca058c3ce848b09f607a427d8217000a14fc1ef80df01aa118412c81bf029d037e589823506d208c2020cacb16a203a4075851480470a1402080df0046098c1be865904ba3e9407b84b1047e1e1a07bc885129d008e06f80410532008c75683350cb2419458a867109e61e4a011cfa5042e00142cc85a100063cc40ac80f70cb2196c32983c70852148c3378023143903de10b8005000603dc1be41598dca19a410088850cb21a3c34983770042142a06fc5990b420a1406f826304ba058c0af800309260dd41f5834909620fcc11f896a81bf085c14c808b02c601c40b2815f0082168400182850696124c245815906d20634065842901aa14540b4806501be0afc18180f110060b64335837f0f8a2c5434180490d8217f453c84c90a221ed43a987e71242145c0c08a2b0382285a0c0ca75155629f206fcf310dca1c74065808b00e2000c14283c701be012440885fd0e2210dc39b87b50f3e16fa06fc0a106fe060406f84f307eb0964408418d811601c458980a70e1a08d429c856b0772186c787823d02db0f1c12c8a2082b3022c0388375066a1a0421482ad110a0196349818d0c35010603282990082028404d8003050a0564131825d06fa0dcc32c865302760d247d2816c82b30a1406581590b32000c7d28325085203dc32c865b0ca6148c34886710cde1dd440a40f786ee125419c8225076a03dc28a432586fa0dcc32c833506170f1c156406582c60a6400180410136028409c85990b420a14249806504c609741ba83eb06920fcc0b6c4b1064a1e1a032c48b0926010421481630532000c04d80a1027207e414280cb02b2168404580d50a2a05a41fa823706d200840b684ad009208a403580650bfa1c4c510854114fa0c2c2fd8dcf058a32ba2fec11708e605cc15244ad8142000c1bf8181046a03c42ff84f30eee14e430d825882db12c40b681dd078e12b451084138e221b6a1fac78707da1d3410d84d107e9056600280071702003c578409782b2025a0a7c7c70d39025e33084c880830a640a78b51086a104c1108d671afe361464d8d511b02010404b8766829f0d2c249848b0cd22a043028a0b163e17f40a74305860a1e34329837a840b379c1028df0902b09643bb4811944229641d089208b7f28542df8a228eef29e40ac877714c9201e73e878119c91fe61318369036104f61f5813c8edb0da40c443ff9e2a2cfc29c83fe8c4b058c45141e98eda17141cb8258829f18940a788c303d117c603580af0be11e6e21184348a83337c73d85411cdd1c4e6c38d7f1b0a326c2a682c48d17098c1b58188873f0e7c7ab40838106243a332c307070a3a322e2c5c50e261e6a083c22d020e016421145c58d161e6a151c2a31a3e1a7c20483cd05ea38c2049c0930cc9148e2e2804a818b031429147cd870a1f3434f445788ae070c34f47d781e2078a3e6c3850ff113ae35284ea827b04f41ba47c79cea360c22f8e6a88ef11dc58e44418882125233ac44d1e1e19d43e145b38b6a16cc4a347af8ab21664347860f086a0874277456980ce01aa220c55908820ed42f1904300d616642b487e48f4f13ec3b0879182c60f5a1e6c3cd1a6d068e0d481a300650a3623982a51ac21554146423f847e0c921dbc015076d0c966b0811708e60a942b1804f0aaa0c922e2c0670b891e2e34885eb10a5) (ReplayFast.packedGroup 6 0x1bdc112833902ea10941304093803602240fb82990b1a146c032408980b6006c2478ead024603da02dc217000a008c00d8363011207dc08382970b1a01941ef853f046a024c02c805b02b502261b18023003602241b1802300360a6410b80050a3e0f7c11a8189003a007c2af83b2820f0a640e08253011103961ef880e81130f7c29f8235003e016402d8b1303ee070407980e480cb06d4785870480bf123c1be40238046006c21886808047008c1318217000a000c00d86d30b42123c02f8485042e001400186d306c607a428d851f084a10c4378869901be08a419084a10bda0982011c01b091e000c36985a104c6085c002802300bf1bdc113833b015e0084025402384c6085c0028299090a000c369859906c607a428d851f084a10c43788699045219c41ec826d0e0a19da00dc28500460a5c2c6801b0196154c2bf80650112052c7ab8081018609b40838b0107be017c35f825d0926058c24587a712d61b642bb880b0519041e0118297003615fc0448f57010209b4060806504123c4c2498163008e0e7c16a82d106e902260328023052e006c2bf85530b1a0824044810709d215742d184f10102030c216877b04da11941be410780460a5c00d808912a60194065858d050a0d2c2148b0107be168c75e854b018a09744b8896b12ce16dc315867f08161d341f787691e990316118822f0abe0cd4129830a811301940118297003615fc2a982090696022427481f50ade12ec3488695060a03f4404837d04ba12244b683ed020e0fba044c06500460a5c00d86e70afe10a475e808906fa0dcc7d284890cb61964329832506920a4415340898046006c14b84291d7a01942bf855301960824142834b05c60c14775821b07da1e1c3a683ef018a04cc295406581120dac1b780650046098c14b801b0afe154c2c6842907be14fc580838b0912196c345823503ea007c40284fb05ba15840b6408980ca008c1318297003615fc2a983df011205943b6408980460a5c00d80650b1a2c042148ebd07be1b64131857f0aa6032c24a847102ce0ddc756833b076a148c04484ab09d1022614284fb02460f1c510841301121fd20b3c2630dce15fc2a980cb050a0b8c1b18235003a059c2af826d09f60c8477b8311018a096453240898816085439386dd0112137c2688778811319fc40380890812324c3c08d4080cb16840118263052e006c2bf85530b1a08241428429071601941b783710d9e10ac02584890cb208f4338866f111613a404b812307ea053a032c0230036098c14b842907163af42d082370afe154c065858d04120a1410080650376052c7ab816302ca0da43c88081031209b42b58f13047a03e412c89210d96321c048838508160caa0ddc5a104c608dc2bf855301960a141bb8ead092a089c19d8f1308e201ac11e826d037613a41db809719f20f1c0e542018b42098c373857f0aa60db40f4849503b213a427584831dd60c441908f130e2907663c686950791072e06281590386060e4038e8882b3081465b40c5812e102c10a867f0e4e201c36e84e5092e19fc04484090879022600690251d1d006e00d8089018a1a04249865904c60dbc1b5870d0026007c29f812502b1031634080210113006c01180c5209e022421a8273083e41342c981830cf2088c1f186d91dce0cdc5a4837a834f1cec127864083033bfc069846a818b0314340413588a2066c190411f92d6170c4b887010e0d031608f802304c6006c09a836b018904d630c86d9042e001414b853f0f360314040836906760cd41368495009619e41da8f1f01ed047e00d8363018a098a063c217000a14e43d481ce818b0f7c21a879b018e08d200dc023052e10d400d80c5209e107413983fb083e19bc1f1811f06fa088c0c1826c823f09cc8278263209a164c0c1833507cd031600d8435018a047c32c8134823f1a0421a801b018a023425d834b0042124c2448a810cd22c7c2a185f5020f04cc29e40c58b42008c14b82850846074c0ef8081018e09b4338839907c60fcc062837d06ea058c02382d4818b19c41cc823704c63ab407c81630ff21e443a786950cd2096408f8a64803710d42d08023052e082400d865903d2183c131821d018a1e6c0c083fb04e5006e21a85a100460a5c083904f083a09cc1fd841f0cde0f8c00d818184e6413c8268593071a15e4111837a80370824131904d0b260e3418a85b1008e08a400d4107886a041c34040c58412074c040826d1e260b4418a80470189056e0d1855e820f168414b820906da098c1b78363092a041c35a821d011a1c345238483003a17bc224826d1f8e13ca083c217000a0a5c21181d303960764040818904da15ac3388f13090608f425b831081cf0f7c32287628047008c14c80e7020e028c0ad826304ba069c27d896b09c2060432c8762830309640c086da834f097413180a30142058c56f84fb0636032c17180d501ae04844b5804d058e138462b8b05016231ea0c0c3970b85056e0738299020e028c050809b00460a140c08217000a0f7c065800301160d2c21480d501ae4174173805f051e1b640d381690ec608bc11a8321046e0db402487d707220a7427d804b0c42141c0df8a7b124229e453e8a65091a1fc40b887b50f661a6c3f387830ae2191c20882f702b5060614c8107014602840b18217000a035406b863482b7)))) (q (q (q (ReplayFast.packedGroup 6 0x167c00d402780ae009c03080f90b2e167400186d50926123c215848905ee18f42e680590642114412c877080b3165c2ce800306e60f0c2858637078e08fc510836101e6093c12d8c9480af0bdc02c836705c603e42cb859d00061b54247876109e212ec0138061092610ac244834b0c7a0a142e684270266022c82e8071026a0eac190805706620afc2ad821700ea29e446880ff03de3df2099c6d5000616742cb842b04ee13ec3b081af039a012c1038771022e0224239825b10d903fe4688ad7149501d608b831707220a9202cc0f90b2e167400186d50926018417b8373091e13ec27880270856173421382770a16081c23786f5067207843b88117011211cc12d80f6804f009c02c82f700c203e42cb859d00061b54249848f0856122431e82850b9a109c03a80df0f7e417412e83311ea60a3410182e712d501d618a836705c618f4142800305323af403a81fd0c92160409a804b01fe0e4c354821c81ff047c0d384b480eb000c10184b305ce0a5407281ff018a096c438402780b2018407c85970b3a000c36a8493091e10ac24482f70c7a405c1db812306e6165c14285cd084e066c200863709660b9c07f8297033225ac510861f00ea009a07fc1c7143a09344a881ff08160954072405985ee018407e80f90b3a000c249848f091212ec27d84f10ec206b40d485cd01fe0d9c09986b308de1bd402c83bd046504ce1a583e3033e22a43a5853d12e103fe24983b7091e16742cb842b0daa17341cb40f980360bda030c0ff05ee006c00186d5091e17641b7836b0c7a04cc045807100360a5c2ce85c7046e0a1400185cd0096098c030823f078e03e4229849d0bda096405381b303ca081414ac295156a2a642658aba852b0e2c14a42058e0e08145328a79099e144c3e587b30ede1e0c2088385078a32da11fc003049a0a1411f8a210ab609642f58404849b093451d8a4509ba28ca126c24d145e134c51a424d89a2135c51e423f94420d841c884691ab1018602584f104ee081c237826f0ab60f1c5108117054a0184239413381fe0bdc00d80030daa123c2ec848906de0dac31e842705323af41318217000a1734025823f036e04cc1e3838f04dd04ce142813314421c1c12c85c50bd63bdc226423f809609dc103826f078e2884044887c81ff0bdc00d859700061b5424785d9084e12241b7837106d608dc1a5863d050a03f409183b7080203fc02281ad052e0684126901b09660e5411f830d0f9a187c2b340ff8036109c2cb83b708020d2c2e683b7024603f411b82850b02066c1cb84b301fe08fc0e3830d942e0c3451d88e1117d071e1f481f7038d08fe1638351047e0d5c22b439784ee09b217bc00305ee16742cb842b0e790be6320873285e713842e184f485cf0d440d3835705e50416173810505fa0be46f943918aa22c242ba40c98c920324090438d8caa1d8a11fc23f097a29142638a4086a30d44163438b897e135c55c435789a2131426e8ac086a30b5439983511cfa151474942938b321a543d240bb8b2a02ea121cfcd010d06ee12181ba805305e4014405980b208b2103c5890f1505561ab81548177081c05d420b84160a4a093c045024d0e2601b83e0821b043430985ac847f130451d4203847e14c478a4195810e1ba46dc40478642011c1014193832206540c98cfa86a702c466d40b5816a34ea1a4ccb71976118c6584313862628aa16ec6eb06921a2201ec0150079009e013869e82b712540ad8ecc85b70b743ea82da86930ebc37541919ae239140c88d2282b7056c24a434381d2120a19bceaf1ca9038602880e086570f2c73641a7834e0b1a192c1ed0b4d02ce2c680b31ee90c5e08b82a504aa11ca07ac2dd05b603d4786430f93c626dc3e089e4861b12e43988a3a86170f1c043836905b90c261e38051060b26844d589a5135226b421c899e83ef0a8c0fb840a860326ec45a88e113d90b4616886e085b314e4319852880ab085c0028054820b375c1808e78810f021c16c8105095e3542082c2fd05f63572043c105010e37341848d4e85ff1a941e442f784d21a020dfc4e1037d0bb617e82f91be637942068d1685cf372472242d985fe0be41808d8685ab0e2477f42d185521a02162c7f507e10aa600d8268854f0aa44cd42919a82351c689835119250a3e07882d8837723d40dd428d8a72126425242619f9e0c3a126c3150c4908fe59f817907fd04f609e8374812315540488de50a9a378a111c47f08fa1ff210ec3c1053e0f8a102c66507f908061e082d883ef0c1c176834283d3283444941cb808a04841b68ea083772aa42668ac082eb11ec16d416782ce003438b8407191d059e126840a82b70ed439087b8820f041c4aa41338e221c92083c95110d2255c46e84d311bd03de434886b10e221dc1d1887281e70d841278468803307bc00c40e78afe0622062c3e901ca034c06240e599ca139465b40c59a26351c20b8d3a812704743284023871a149200dc01b0922008a044c47301a60c3202fc3c306e5008e00d84310d02008c131405b879a39ba011c05b042e0014011806f01ce1e7202dc01b0862016c00d805f00b6008c00d8089052e041c072408980b6085c00280230036123c1bd851d0a3e0cec19c825107be08c400e805905320314079828280b7006c218802300de006c02d8089012602940fb8217000a) (ReplayFast.packedGroup 6 0x1a4340800b801600bc134400b805e0064005861913ea1b542f085e505b2008e3588030801700bc00c85590016124c30a80310b9e173410b820e801700bc2cb80190ab217cc0018031042e001401f831904ae002c36a842b0c1a16ec138848f0cbe109c0138023038207ac02381b51cb607941a280550169011e25d897110ea016a011c649053a3d4c011876b008e01d201fc02f0062085c0028597003215642f98003001618f436a842b0c1a12242dd8271091e0eec32f855b084e00fc0f5831d04ae009c228805900f206cc25981e50cf60b2c02ac6630cae25c4269805480f307ac0188217000a12ec03c809d035602941de839d10da25c40f8805480b30c742288597004e095c32f82e3050a016425987711e221dcc1c883571162394a02cc1eb0062085c00284bb10da01e404e81ab014a0ef41ce897103e2016203cc7f303ca01d64b8805b870e25da02ac0550cc500fe32f82170be60a1414e831d04ae114402d803f0596198c3d18054807f13ec2e1803f0969016e14e84fb00ea047c4b882cb00b101561c38970801700c410b80050ab2002c30a402f8032196400c802f0ab218542e785cd1eda083a017c019005e0c6c3a4402f805e1d2400c402f885e00bc00c85590b9e173402a40598a260e1c3da898b0df2257202ac6590c2a106c1d583c303aa022c3c8837a805f006401783c10006002c20286590c05011e0dd810c807f13840a7402f8b9a173c00c82e30ab213ec017825d0b8601f42708d831bae39dc6158e05007e18f420d402f8b9a173c00c8559042e001432c841a804f3bb439140198032167c168402389f6008c3cc88188047204c2e1805880330b44217805b00320c8417182d1004e0a140018023008e122c228805509f600bc2bb809704b225ac37f80e480ab016c00c8003004e0b440118047091607cc213805505d613c47d4405580320b4402d83230006009c011804701e6022c03881f30642122c2288365057e0d2c17185c7050a173c2e6810903c61014447855b0976015418b888714f229d40f885130f6a1d4c7718a4a80ab02444b58473054a045c01a905a808f0c8419185970b3a12541bd82ff04a60b3c198402380b6006419082bf06460d2c16885970b3a009c00182630fda26bc10b849505fe008c27d829d00aa0b4c202822900ea011c14b83030a0e120c0958a790a261ed43a9832d1495011e001829904f2011a03ac50f02ad0156011805b00321fb41908285207600be27d82590969008e013805b135e125413180190fda0c8416885970b3a008c19789fd0b9e019a011c59d0b2e000c17f80230b3a165c00182ff016e120a011c76509050066168842f00b60064011808b014e3d4c03d8079151a0ad40b180b9063d008e168801909f6024402d8027053200bc02a83c100ea058c0b0831f00620b2c011407585320f0417184950abe020418a837b0ed61d6c0a380970b9e01d2040c03110be08b202ac02f09f60a1425a87150916058c18f825708a20bca017c29909f6171c142823704c626bc1348217092a19242af81fd06c60c54002847104da1dac11a875b012e109c29c855b01923c7c01780550302031202ac88702b20b54399846b100e160c1c484091d1d0066168805b0b2e167401380030232045424a82ff0b9e0064040837b063e00c480c80550b9a0a642ee804a81030064168859d0b2e000c013805b0232125417f8081038209ec20a408180060b442ce805b023a04540138119092a020456485e7057a08ac14f40818532009c02d8119092a051c16883c30032173c04882e304da413404081a300ea1dcc063816712e1031e3b884d10ee502d6299877280eb171c14280030ee6102c33f82150b9a093c39481cf0dbe10142ad85728033000c168805b004e046424a85cf0b3a165c1428263084e09a40b7821701be0d2c18a82990b9a031c202822907b201d400c81570c2e1bec5324019816a0ae426180c511be17dc54588db0032295205ac2910986031406980b519d60d240718cf480eb001407e84bb034604ac261807501ee23541928a4e81ef07c429e88c711a21cfc46d407591b214f4544405980b2336a030ce43081a348a02dc075091603dc16884910b2e167401380030b9e1734213805b06ea0f0c1f58637027a0f0c0af816502c603e41e380f3144207840d9825903a6092a02dc0f700b6021c12b894e80b70b4401884270b9a173c07b80750922009c12b805b05d2044402a405b850a0a6475e80ff09f60b14030853305da188c02d40ff8916085c002819b02ba058408880ff00c23c2c14081b481ff085c002876109e20a6c29240f785a2109c2e685cf00ea1244013848b04d20da40b1816501ee03fc04580a700e2114c07c40ff89f608dc142826305320b1475e86c701f206342298279114a0d5207cc4fb078e288420982590b8a1dac40540f782be05940b1836901e6022c038826303c206cc0e9817702f20774137816c81e7058c3d381b680eb01d4013837d05a201d401380030b9e1734217849504c60ddc10b8005044e0ce43aa407585a2009c134835b0b2e167400185cf0b9a10bc21382570062125410b82ff000a012c07980f700ea021c126811b12a103de00980150802056c11640f389e209dc33980f700ee06541894075824a406c1a14061820e28aa02cc0d31a65009e01382f700af)) (q (ReplayFast.packedGroup 6 0xa434a80fa8053000c005872b0016028c0fa80d91d621a442bf85530dce0edc00185a10b32167c00d8795005203e413682691f8e202418880ed0ff61fac35a807a81f73ac44e44023878609d401140f9885e10c437080f78862002a079c553008103a6074851481cf000c2278e5a81cb04c41a7875c81c7162c38d40d787861f8a069c80d06b5033e0f781530e161ed47a88f7b0d9a2652056c70914d102ae2318136814310cc00b4079881e0c82026c00109290106055807906de10cc0018041015a07d41b580cf0d0e0282020c00101aa035c02081a1009a1fbc13140bb83ea15fc0da40ad80f20dbc0558001024501e606780bb086616a4056800106ee01e40fa84330afe1b9c13181b504ca0cec34a8691007d01e600080bb0156033c1bb8431086616a4056857f04c60144756833b0f5a1df4000803d1f9210cc2d48f0d0852243c77581f700f102ee0558003015a02ec08a811d0ba502ee0558363000210cc2af801b017501d60fa81b5022a047403a40d18146048a056c0ab01aa035c0268003008a000413180d1015a0ef401685bd0c91034606a80d7009a011400080a30241032602889ca817f053417040ab817e28fc05580bf019e10cc131814d0d0e170205fc0ab078e033c02d40ab84c602ac1908363019e10cc0a68687046a004c00e801f1f9219ac170857d0afe0e6a055c0cf0a050286073826281370144483409180a200044554021847a13cc23e8684801b175c2ba4001801a076c002821700020244088800300422b4c2de4091800200340ea83d7011601c2041cfc701a101d63a881a2801b124c00081f9001a0464010850101aa049a010c0010aba15fc05f80c10705003603a800101461d7c134848b001a057c0b1836906da10cc010800106d20db40fc807501aa14541238179051e0c2203ac3cf000100360b1800101460f3a000c00d0072076c002821715a60f041e1849300ea032c06982670002022c04d80b904be000c08982ab12d62bb4602896717ba0f4c4a7895f05820fda006c00101aa07e406980750142000c04d82d7092204e401984330926038c12b800d0b5e264c366898e801b05a407e808b012100060698257010601d421480e309220a140a584330196003475e896b0002086a006c29900e90006055840b01920b0c2ab840b04221cbc2b280010019020e24884fb09e601d40fc842909160a642bf80d90106166405f86850506114478940e381a609a206fc0df1ca100360068c9281bf39ac71b82e50e81034e03a80cf8866006a064c1831bc1031e34b8292818b0f547664075892601d43af40ab89a218c203ac26904c607e4062836d06d2058c06a8fd3046a14e405583a900e903163af826906d207e406c80c1086602ee1318687046902de7388e7706a6375a05ac6e3182d02be72886fd1af102ae29682ee815319bc3e140a5800602bc3c9409184360fb40b8874c81130e9c16e40218f92053401040818d5a1a8c2d2407d8e9a086c26c83ec80af0dfc373403586fe0362017c67508ed0086343863b0b21005e168800b008e008401a86530cb2122436a842706e20dbc1b585cd02a2098c10b8005047a012c137866f163a01d400b8051060a07dc3be4017802e00ba01ac00b019e008432c8489008e0dc41b7836b04c600d40eb8234806b098c1ee80cf046a004c00f81251e1e014404e808910f100860238021008e098c02380570da200d400582170baa001405d807d02c6016c1e3807b04de007c33881b080fb17541bb407b8402114a03cc21f00ab269c4d28999135a238c4d04035808e015c368859b0b2a171c11b800b00060b8c1b1836d04c6085c00285cd085e015424a80bb06660bfc27780910a72156c0a8866f1eea01e478f809d058e0b5401a82130e521b7c2b982f880f30c84283809c80ab085c002859b0b2a1b4402a40578b9e011c213800b07ba08dc40085cd00ae058c24a8263042e001403c8fc1076e0ddc756890f0c721e5c1da804b01023c7c2558ef700a2176c1f882a300b501e6023805702c60d2c1b1831b0016033c2138263016a085c0028801092a03f40288079014a01ec05580a900fa12041438181098502a603c80a50156001424a80fd08fe0a1c45580a910f102ae35384dd13dd02a60f6830111be169c2fb89bc80fb085c002848303a202a203dc00b1002001424a85cd097601ec13b8301009622ac1038879057207b424185a7025601f202bc5cd00162004023842707ba033c2e380571f82098c10b800501560da424580b50c760144025815f06d202dc4e282591dca01d205bc4f1095605d407d830b134502ae1318217000a08dc24a83771d5a11c41da8639009612ac048809d06c2016c15d86a10d19015e023836d06c617341318217000a015c00580cf084e173413180b51002014410b80a5000a1254055825908fa012c1978320815717340058801015601ee356807a816b162c5d7840081571d8410b8005019e012c13b8207090602a60e48188814b0c3c457409d80a22712040c0ab008a02a203ed001137101ee0de895280f322b44ec89dd136a276c23a89d280eb0f1c02dc0511345016600585a880af156420d40558d221e3a023c00b056100fe1288522801b1024006402f808a0492005c02f04d2015c005402f801600662cf8680801700bc00c800b0f3900be00580190ec6) (ReplayFast.packedGroup 6 0x16002821704ce00c42a98680800f022c003400d809e00dc2a785630019001e0038070807b2a3407580e9014d00ee0bd8718802710cc00940338d1609a2013c0f7100100862198020804b10cc051802180260a6200ac00100820dca009c0130b5200cc0098953002a004c1ed82a90dce006c1428033004e095c012863d0516139c010803b02fa00f436b81bf0e0d0086013803307b6004c00d82a9002a0094010800104ae25dc1a6897306461b1407e8945115223e44ac85b503ce04c424789710a32136c2e580cf0f621e14000835907b6032c4b384291d7a13f4058840a804300042bf828b0732095c1428021007a0c8c16580fd12ee03dc4b988a912b225c436284f8807b04344bb4025800200f4462835b004900f600087e3004b04a47ec8532804339147218e491b8601840554015802616341ed82a900021b9c2a9801b050a00cc01380cb04d641341418015003a09f40fd82570b8600840478139004a1f8c29981251c8e002466740258002004c154858d050600741ed86e70aa609f40fd80270066006c00a82570b86008401e802501960d0435d82df05c625dc10d835f016d008612b80210b7200f606e82308043090c0ce87aa802700fc00d8021004e00cc000858d0026017c3388283007a021c13482ac80bf1a643698269055a01f40824013807e0f6c2bf802700420234019800104120c7c19180650ce20b2c16988970f2601ac369825700f6004c56f8ffd04d209cc02f896680f71254134822d0c3901960138323006600042c686490505017e3f185328087064c0c88d29031e35e201fc0270c0240d409e4021804200fc1e18027027a180201fc0210786163410485a107d600fa010c3db0aa600842d080010b1a082402182ff08562b8a021c021007f1e3434a869107b600042c682090dce15fc214801b007e09a411d8043023d008601980010b1a40d413f8f750a8e02cc010813303f611441d24021a06a163413f80250166151c01980210f1a161a010c0850d6a120413e81fb004100ce000858d041207d402f8029206a0f6c3bf827f1eea23c42b78033002a00747e38f0b076e116c16584810125017e0fa80270b1a0f6c3bf8065035e0f7c29f85a90036272413482b30fb6146c278873907821adc041874f0dd203b42258f0e804f15644a18001003609a414b857f0b1a1eec07b8b0102561a3c2148027096e1b9c2ac805f0a661f8c07f850880bf163458087bb0ab20824308842b01b20d1c03d40438036031a01ccd9d00723574028800b0196010c652403980fe35740288039194a09a402f80cb056d01fe01c860116da0472004c54f0011017e6ce80438f023642004c63f0012025201ccd9d00a232942e38d5d02363642015cecd0416112a011c023066e399a011c0231cc2117472840239d5e116472740078116042c0158007000a085c0ed81df008a000c0cf805f016a010c1b78487004606b408a896b0072080c03f805d005900e601c800505aa033417c404380be010c00282170786098c1bd402380be010c011801b0c9502d602f83c30dee00aa02fc0430056022c05c8039000e0f0c022831f2036017c2478eb680bf0f041e18243016a2882021c4910057017c0d6808b0172008c003802b01de11b48158001063e072c340402b800a00e4045810b041a1cb43e785570086014402f81ad0172001c06b80d1005630cc0e283810f422f62068c55708ba0344183837881a3034422340d7800a00e4045810b041a1c9c3a280b9000e31dc5f782f501ae309c04580b917de001c63b805f035a01140b1812101b61f4c1c087a117a5035e5f78005063e302c193858481a319f427d405f811602e4011800700be0fa406880cb1656035c37040d1800e017c04580b9021600e42ab80d081af006c18f40d187d2001419e8b0480bf1aac00386b30d32022c085819f0072008c06880d700be032454580a309c6248a02fc03901ae067c045810b0d56001c359869900a2017c37940d78072067c045810b00a2070a068c051150207a402fc4d309ae04da011c433000a085c00b8030800f0524003868102921acc3558022800f052408880d1029200040a380d700be1ae40cb82e304be032c00283c10146170c5c08af1000e0cf20a3c1490002017c0658111050a051a068c14900020344088405f8636017a0a4c2751f3e001206ec5370a5a002c21985a280eb0f3c2bf86e700e9003e0078cad1b9637142d58d9e801f03741c28cd1001e37f20a3c00516fa2bb4003800e827b010413441398656390a049c0930c6904d616782d88267052413e412b8b3e006c134812984ae259a093ca6b2066220a092cd091a4a34b40558d28823f168401480030ff6048c14c859f023e1d6c139904d057e3b942a481290f76021c5158951114e25540bf894a823f0d6c2cf89670a661eec04382ac819b158c10687290dbe1c9c3a38557047201440668789001d00ae015811f055e032c028800b133900ae7208dc10aa2093c71c805100561ca436f86671c75047e6e08e4100a233343c08e3a823b010400b411b8aa2095412041198c5e1b2208bc4330015044e050801a82231d7c158410d91f20eb44a74109809609c47cb81b8820f0bc44e18d7c81ff1ee43f140fb80061caa06cc6cf06521e52014c00b01460f3c00580a300521a5c07d407b869a14ca014c00b0146))) (q (q (ReplayFast.packedGroup 6 0x122421882690a5e00b4219802107be00043778039045e08c476683b5018a18e400f80c10db2006403281f5000e3b2a01cc431004200fc00e805b04d208ec01e844b091211c4009800101961f8c028875912a5007601f843100b609a4297802d0866008429f806f07be0a140008047045e08ec24a828b001e0044011895303ea00740298f1508a210b401c894e803b1d840008743059a1f6c200801d0075008e33a8022802300041a680fb0021003e00080cb0cae003a023c03f00b6011c2188269005a10cc01083df050a00040658495051618bc294823108a2012400e890f0e86013c12b896a809f0be416a8173058d011e01f843100b610cc010806f000200dc24a4043850a13a439a402d80420162014c23b009a0a2c4a7839b09510086214803f008e016c2d080210d9e197431680a48043016c010803f0002013c023808d000600b413487e3026a01ac2b6802900260c7c129829901da015a016c03f000209a41ad4021807e011c02d8001005200b40108087000e0fe4510402d80b600fc0238433000200a42cc812b0a6610043248043005a0fe444f82690fb9016e088803f04d101467328cd51cae294c728403f8226017c089803f0862001402880cb120e022404e403f886616a4219876300b6000c06e803e80b710cc3e8405780022a32027c04709d500d60a28034807300e41534045886625dc26e8786801b092400640398072041a020c237022100ce1a580d2804b0b8c0ca401980e20092003c323033a006402280068033015400b805502220114000857f00820c6c09181f5000a126c0198618802310cc4b985b312d21f8c247848900320a741f7874d0d9a1edc3a5894512b225b43da87b10f7a0efc05e80110c521e7c3c28419094605a423c83e512de10dc3424037806e16e2023c0010866015c00280130d221a5c25d851b053a098402e804f0232018422a87ff0e3e1ed43d9870b0cda0144023809b0122016c072808313610186219814d0951013e0008057092a038431c804f00ed017628d800100060174063849480bb004c348851b04c216842cc800100ae000c244806900ee3ada02bc51b00aa16642d08003018e01740008029092a01a402b405d8016015202bc123044200b202ac269022100e617e82fb0071011e4688a21069e292a01ec33f1082264426e8984806f050c09f8056805b35cc6a78c991af609542ab826900a2011c0658ab31ae900660978970802b10cc0618036801f08ec0074011810a1c0a002c00504d20042002c005002d004600880050561004600c800580ba00b402a803d0e1e05e429a8015000607d444785bd00920b8c06a8099013e028c06580f900a2002404e8061000a1fdc057801100c500160018433064213ac0a6875f0592001202ec02d00aa00f43878179002a000c0fa888f0b7a012417180a3019603e402e823700821fdc0288009013a018e788806300c201cc22f8a8319c901ce7418cf107a22a42031ca8303150176016805503ea223c01e80630e1e05e400080f906f601743fb812c80bb005406a802d007a015400181f5111e16f40008063116e091402e40638d9e18441b38078807b005402a80a3007a0c6c02fc0410ebd00f600a8055034200f40fa802d01aa01f400080f900fe125202ac015014610cc02a805f0d261564039405581021d7a016c0f9002a06b404f80030132035403182a1027613b4051802d0866004c348869704c2053407a8308805b005404c809f00060354031813b035a0694051843301f201540168321003e19ac0098261017d0156150800111d5005600080f9079e02ec276855d00ea00a406184bb000210cc009814d0d2a1a4434b853b04c210fc018805100aa36e402080150c5e0df2044c05110f210cc049810303ce02541a580510142032426a85130f662734047866d0c86022c2bf8088814310cc04a83630c0102260c280510112016c10c89bf1e260cd4131875e812b0d2c02880930192127c295409380a2024c0008878812701440488860811f0d2c4e586cd0fd214aa02cc429084e0162042c0850016141427f8431085229ca042c0850a0a13fc218842900a22782042c6e100a2141427f8433085e109c00589e080ff1844275819680e7000c039807e80c3134426289e8805b07d42bd8521064201840164083874205aa002c0050fbd0206002813c80eb001403a407f800a042203ec00501cd0106002804080f700141c64071800a088a034c00503b101960028522806700140194063800a0a22030c00501e1017e002808080a70014230404f800a1e32025c00508cd00fe0028644807b001428a403b800a08ca01bc00500a500c6002804a804b00142534021800a00f200ac005002900263be8009025629ba004c03f0cfa14fc0938001006e1df40108a1d06ba3f042fc8025123e028c218803f14d627fc2da81270002032c018823700a229a405680f319b234b42e580091ca9009633e8037143a17e401f81270002233c0c28101024600e2010c03f024e19f40378013006e29b43be8031004229a401f8431024d008600088cf004a247c0f386c3088a061c3da8a57004200ec0aa837f149208941b18062806f00dc01fc1170ef900de0028127006e1df4018812b0f3a04f201bc069006310ec10d401b800a1a5c1c640078042002a002c007000a028400d85530dc1) (ReplayFast.packedGroup 3 0x10cc30e848900da043a004c007086601ec00185990d2610c42ac80010a72177c30585e3002a12543f58141039200d2003c43300420f7c016800900b6009c01f800704d2168c2c4853f050a004c00c822f004a08ec007802900221d840114019886600841ef800900b6009c00c803f04d2001c2d1858920720a14065862f0a5211443a1801f007a25ac082804f0c0e007200fc03f04ad0076317863d04d208ec2dc803d129e0744326804280330134004c489086600fc13484850042001c44a83df003208bc11d84710b46162481c800101961b643f180090062011423e874300a10066242802b09121b62003c03f003a)) (q (ReplayFast.packedGroup 2 0x5c000c03f000210cc06580070862006c00185a90096038c002864f092a11c431c847d01c2286c04b804100a1000e1428007086600fc00d84310852004c00080cb00f61a4c002868f00060024035806704ce003c01780a90a1a125404b863d0c22003401b82da801b00cc06f8e011cca003466a400f80ce) (ReplayFast.packedGroup 0 0x60154000800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26890 : (runProg 6 (evenMask 217) (s26890,get4 s26890 0) p26890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6454 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2986,Z7339,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4838 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R (R Z5740 u32 32) u96 96),Z1074,Z1074⟩,⟨(R u108 Z2225 108),Z6700,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3189,(R (R Z7745 u98 98) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z471,Z5071,Z471,Z471⟩,⟨Z1303,(R Z6006 u68 68),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6895,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417⟩,⟨⟨(R u79 Z659 79),(R Z5285 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R (R Z6190 u82 82) u94 94),Z1452,Z1452⟩,⟨(R u49 Z2718 49),(R (R Z7119 u94 94) u99 99),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4270 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R (R Z5535 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨(R u104 Z2013 104),(R (R Z6500 u94 94) u99 99),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,(R (R Z7435 u94 94) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z285,Z4916,Z285,Z285⟩,⟨(R u24 Z1136 24),(R Z5803 u102 102),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2314,(R Z6744 u68 68),Z2314,Z2314⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6054,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2509 49),Z6970,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3464⟩,⟨⟨Z702,Z5328,Z702,Z702⟩,⟨Z1506,Z6234,Z1506,Z1506⟩,⟨(R u118 Z2797 118),(R (R Z7178 u82 82) u98 98),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4527 u32 32) u96 96) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z976 24),Z5577,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2099,(R Z6548 u98 98),Z2099,Z2099⟩,⟨Z3080,(R Z7631 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z331 79),Z4974,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,Z5865,Z1236,Z1236⟩,⟨Z2351,(R (R Z6776 u68 68) u116 116),Z2351,Z2351⟩,Z3264⟩,⟨⟨(R u79 Z551 79),(R (R Z5197 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,Z6100,Z1388,Z1388⟩,⟨(R u113 Z2535 113),(R Z7005 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3536⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6290,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7226 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3767⟩⟩,⟨⟨⟨Z158,Z4735,Z158,Z158⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5661 u32 32) u96 96),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2146,Z6608,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7674,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z5028 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1287,(R (R Z5964 u68 68) u82 82),Z1287,Z1287⟩,⟨Z2367,(R (R Z6840 u68 68) u98 98),Z2367,Z2367⟩,Z3324⟩,⟨⟨(R u108 Z604 108),(R Z5249 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1420 u32 32),Z6140,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u49 Z2597 49),(R Z7058 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3602⟩,⟨⟨(R u79 Z755 79),Z5393,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z6406 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2943 113),(R (R Z7253 u82 82) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4006 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5461 u32 32) u87 87) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,Z6464,Z1931,Z1931⟩,⟨Z2991,(R Z7356 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4853 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),(R (R Z5748 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6714 u68 68) u82 82),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3200,(R (R Z7763 u98 98) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z481,Z5084,Z481,Z481⟩,⟨Z1307,(R (R Z6018 u68 68) u116 116),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6905 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3433⟩,⟨⟨Z678,(R Z5297 u106 106),Z678,Z678⟩,⟨Z1470,(R (R Z6198 u82 82) u99 99),Z1470,Z1470⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7131 u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,(R (R Z5539 u32 32) u96 96),Z953,Z953⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6512 u94 94),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3037 63),(R Z7449 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4926 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1186 24),(R Z5813 u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2326,(R (R Z6749 u68 68) u82 82),Z2326,Z2326⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z511 u106 106),(R (R Z5158 u102 102) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1355,(R Z6062 u98 98),Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z6978,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3489⟩,⟨⟨Z710,(R Z5333 u106 106),Z710,Z710⟩,⟨Z1517,Z6248,Z1517,Z1517⟩,⟨(R u118 (R Z2803 u102 102) 118),(R (R Z7191 u82 82) u94 94),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R (R Z4536 u32 32) u96 96),Z88,Z88⟩,⟨Z980,(R (R (R Z5599 u32 32) u96 96) u102 102),Z980,Z980⟩,⟨Z2121,(R (R Z6560 u98 98) u116 116),Z2121,Z2121⟩,⟨(R Z3095 u44 44),(R Z7642 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4984 u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1260,Z5895,Z1260,Z1260⟩,⟨Z2355,(R Z6789 u68 68),Z2355,Z2355⟩,(R u63 Z3269 63)⟩,⟨⟨Z562,(R (R Z5215 u87 87) u106 106),Z562,Z562⟩,⟨Z1393,Z6110,Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z7033,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3560⟩,⟨⟨(R u79 Z743 79),(R (R Z5368 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6310 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u24 Z2866 24),(R Z7234 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4770,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R Z5721 u32 32) u96 96) u102 102),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2156,(R Z6620 u116 116),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z7686 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5037 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1291,(R Z5978 u68 68),Z1291,Z1291⟩,⟨Z2377,(R (R Z6847 u68 68) u98 98),Z2377,Z2377⟩,Z3328⟩,⟨⟨Z618,(R (R Z5260 u32 32) u96 96),Z618,Z618⟩,⟨Z1428,(R Z6158 u116 116),Z1428,Z1428⟩,⟨(R u113 Z2633 113),Z7095,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u15 Z760 15),Z5408,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,(R Z6414 u99 99),Z1874,Z1874⟩,⟨(R u113 Z2953 113),(R (R Z7264 u82 82) u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4080 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R Z5499 u87 87),Z887,Z887⟩,⟨(R (R Z1950 u40 40) u54 54),Z6480,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3004,Z7373,Z3004,Z3004⟩⟩,⟨⟨Z268,(R (R Z4857 u32 32) u96 96),Z268,Z268⟩,⟨(R u24 Z1088 24),(R (R Z5789 u102 102) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6723 u68 68),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u118 Z3211 118),(R Z7783 u99 99),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z486,(R (R Z5095 u87 87) u106 106),Z486,Z486⟩,⟨Z1312,Z6030,Z1312,Z1312⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6909 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3451⟩,⟨⟨Z689,Z5309,Z689,Z689⟩,⟨Z1492,(R Z6210 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2739 113),(R Z7144 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4428 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u87 87),(R Z5554 u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6524 u94 94) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3056 127),(R Z7580 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4947,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1194 24),Z5828,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2342,(R (R (R Z6754 u68 68) u82 82) u98 98),Z2342,Z2342⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z518 15),(R Z5164 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z6072,Z1364,Z1364⟩,⟨(R u113 Z2527 113),(R (R Z6983 u94 94) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨Z719,Z5340,Z719,Z719⟩,⟨(R Z1521 u32 32),(R Z6256 u98 98),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u63 Z2808 63),(R Z7196 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4542 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R (R Z5605 u32 32) u96 96),Z984,Z984⟩,⟨(R Z2133 u106 106),(R Z6572 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R Z7648 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z364,(R (R (R Z5005 u32 32) u96 96) u106 106),Z364,Z364⟩,⟨Z1267,Z5922,Z1267,Z1267⟩,⟨Z2359,(R (R Z6819 u68 68) u98 98),Z2359,Z2359⟩,(R u127 Z3292 127)⟩,⟨⟨Z579,(R Z5228 u106 106),Z579,Z579⟩,⟨Z1398,Z6122,Z1398,Z1398⟩,⟨(R u49 Z2545 49),(R (R Z7042 u82 82) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),(R (R Z5372 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1729,Z6320,Z1729,Z1729⟩,⟨Z2912,(R (R (R Z7239 u82 82) u94 94) u99 99),Z2912,Z2912⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4777 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1044,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1044,Z1044⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R (R Z7701 u94 94) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5049,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1295,(R (R Z5986 u68 68) u94 94),Z1295,Z1295⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6870 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3357⟩,⟨⟨Z643,(R (R Z5264 u32 32) u96 96),Z643,Z643⟩,⟨Z1440,(R Z6170 u82 82),Z1440,Z1440⟩,⟨Z2658,(R Z7107 u94 94),Z2658,Z2658⟩,Z3641⟩,⟨⟨(R u15 Z767 15),(R Z5419 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1881,Z6434,Z1881,Z1881⟩,⟨Z2961,(R (R Z7287 u82 82) u116 116),Z2961,Z2961⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4210 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5521 u32 32) u96 96),Z922,Z922⟩,⟨(R Z2001 u40 40),Z6492,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3014 u106 106),(R Z7424 u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z275,Z4897,Z275,Z275⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5798 u102 102) u106 106),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2300,(R Z6736 u68 68),Z2300,Z2300⟩,⟨(R Z3226 u94 94),(R Z7837 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z497,Z5111,Z497,Z497⟩,⟨Z1324,Z6038,Z1324,Z1324⟩,⟨(R (R Z2479 u40 40) u44 44),Z6920,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3458⟩,⟨⟨Z693,(R Z5313 u87 87),Z693,Z693⟩,⟨(R Z1496 u94 94),(R (R Z6222 u82 82) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 Z2788 118),(R Z7167 u116 116),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z971 24),(R Z5567 u106 106),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2084,(R (R Z6536 u98 98) u99 99),Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R Z7596 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5846 u106 106),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2347,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2347,Z2347⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z539 79),(R Z5177 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,Z6088,Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R Z6995 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨(R Z723 u94 94),Z5348,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1553,Z6264,Z1553,Z1553⟩,⟨(R u63 Z2826 63),(R Z7215 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4548 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2142,(R Z6588 u99 99),Z2142,Z2142⟩,⟨(R u108 Z3113 108),(R (R Z7657 u99 99) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5010 u32 32) u96 96),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1282,(R Z5956 u68 68),Z1282,Z1282⟩,⟨Z2363,(R Z6828 u68 68),Z2363,Z2363⟩,(R Z3316 u96 96)⟩,⟨⟨(R Z590 u44 44),(R (R Z5236 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1408,(R Z6130 u98 98),Z1408,Z1408⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7049 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),(R Z5386 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z6346,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2929 49),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4788 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1057,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1057,Z1057⟩,⟨(R Z2212 u44 44),Z6672,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R Z7729 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5062 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1299,(R (R Z5994 u68 68) u99 99),Z1299,Z1299⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6884 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z5278 u102 102) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1444,(R Z6182 u82 82),Z1444,Z1444⟩,⟨(R Z2673 u36 36),Z7114,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3651⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1896,Z6446,Z1896,Z1896⟩,⟨Z2978,(R Z7321 u94 94),Z2978,Z2978⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5458 u32 32) u87 87) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6456 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2987,(R Z7340 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u87 87),(R (R Z5743 u32 32) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2241 u99 99),(R Z6706 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3196,(R Z7755 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z472,Z5072,Z472,Z472⟩,⟨Z1304,(R Z6008 u68 68),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6897,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418⟩,⟨⟨(R u79 Z660 79),(R Z5293 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1453,(R (R Z6192 u82 82) u94 94),Z1453,Z1453⟩,⟨(R u49 Z2719 49),(R Z7124 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4272 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R Z5536 u32 32) u96 96),Z941,Z941⟩,⟨(R Z2029 u99 99),(R Z6502 u94 94),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z3023 63),(R Z7436 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z287,Z4917,Z287,Z287⟩,⟨Z1155,(R Z5806 u102 102),Z1155,Z1155⟩,⟨Z2315,(R (R Z6745 u68 68) u116 116),Z2315,Z2315⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z508 u106 106),(R (R Z5144 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6056,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6971 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨Z704,(R (R Z5329 u32 32) u96 96),Z704,Z704⟩,⟨Z1507,Z6242,Z1507,Z1507⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z7184 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z977 24),Z5580,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2104,(R Z6554 u98 98),Z2104,Z2104⟩,⟨Z3082,(R (R Z7633 u94 94) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),Z4975,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1248,Z5882,Z1248,Z1248⟩,⟨Z2352,(R Z6781 u68 68),Z2352,Z2352⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z555 79),(R Z5210 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R Z6102 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2536 113),Z7023,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3547⟩,⟨⟨(R u15 Z735 15),(R (R Z5365 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),(R (R Z7227 u82 82) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨Z162,(R (R Z4740 u32 32) u96 96),Z162,Z162⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z5662 u32 32) u96 96),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2153,Z6614,Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7677,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z5029 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1288,(R Z5966 u68 68),Z1288,Z1288⟩,⟨Z2368,(R (R Z6842 u68 68) u98 98),Z2368,Z2368⟩,Z3325⟩,⟨⟨(R u108 Z607 108),(R Z5251 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1422,Z6146,Z1422,Z1422⟩,⟨(R u49 Z2598 49),Z7062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3604⟩,⟨⟨(R u79 Z757 79),(R Z5399 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z6408 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2946 113),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4007 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5462 u32 32) u87 87) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z6470,Z1933,Z1933⟩,⟨Z2992,(R (R Z7359 u98 98) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z247,(R (R Z4854 u32 32) u96 96),Z247,Z247⟩,⟨(R u24 Z1079 24),(R (R Z5749 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6719 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3201 u54 54),(R Z7765 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z483,(R Z5090 u87 87),Z483,Z483⟩,⟨Z1308,(R (R Z6020 u68 68) u116 116),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6906 u82 82) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨Z683,Z5302,Z683,Z683⟩,⟨Z1471,(R (R Z6200 u82 82) u99 99),Z1471,Z1471⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7133 u98 98),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4378 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,(R (R Z5540 u32 32) u96 96),Z963,Z963⟩,⟨(R u104 Z2064 104),(R Z6518 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3045 127),(R Z7567 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4941 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1188 24),(R Z5816 u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2327,(R (R Z6751 u68 68) u82 82),Z2327,Z2327⟩,(R u127 Z3252 127)⟩,⟨⟨Z512,(R Z5159 u102 102),Z512,Z512⟩,⟨Z1356,(R Z6064 u98 98),Z1356,Z1356⟩,⟨(R u49 Z2524 49),(R Z6979 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨Z712,Z5334,Z712,Z712⟩,⟨Z1518,(R Z6250 u94 94),Z1518,Z1518⟩,⟨(R u118 (R Z2804 u102 102) 118),(R (R Z7192 u82 82) u98 98),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4538 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z981 24),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2125,(R Z6566 u98 98),Z2125,Z2125⟩,⟨(R Z3096 u44 44),(R (R Z7643 u98 98) u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,(R (R Z4991 u32 32) u96 96),Z353,Z353⟩,⟨Z1262,(R Z5914 u98 98),Z1262,Z1262⟩,⟨Z2356,(R Z6814 u68 68),Z2356,Z2356⟩,(R u63 Z3270 63)⟩,⟨⟨Z565,Z5222,Z565,Z565⟩,⟨Z1394,Z6112,Z1394,Z1394⟩,⟨Z2541,(R Z7038 u82 82),Z2541,Z2541⟩,Z3561⟩,⟨⟨(R u79 Z744 79),(R (R Z5369 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6312 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7235 u82 82) u116 116),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4772,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,(R (R (R Z5722 u32 32) u96 96) u102 102),Z1023,Z1023⟩,⟨(R Z2158 u44 44),Z6626,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z7693 u94 94) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5038 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R Z5980 u68 68),Z1292,Z1292⟩,⟨Z2378,(R (R Z6852 u68 68) u99 99),Z2378,Z2378⟩,Z3351⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1429,(R Z6160 u116 116),Z1429,Z1429⟩,⟨(R u113 Z2635 113),(R Z7096 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R u15 Z762 15),Z5411,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1875,(R Z6416 u99 99),Z1875,Z1875⟩,⟨(R u113 Z2955 113),(R Z7268 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4146 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z888,(R Z5502 u87 87),Z888,Z888⟩,⟨Z1977,(R Z6482 u116 116),Z1977,Z1977⟩,⟨Z3006,Z7387,Z3006,Z3006⟩⟩,⟨⟨Z269,(R (R Z4858 u32 32) u96 96),Z269,Z269⟩,⟨(R u24 Z1090 24),(R Z5791 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6727 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u118 Z3214 118),(R Z7793 u99 99),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z488,(R (R Z5104 u32 32) u96 96),Z488,Z488⟩,⟨Z1314,Z6032,Z1314,Z1314⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6913 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3452⟩,⟨⟨Z690,Z5310,Z690,Z690⟩,⟨Z1493,(R Z6212 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2745 113),Z7159,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4470 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R Z5555 u102 102),Z967,Z967⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6530 u94 94),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3057 127),(R Z7584 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4948,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1195 24),(R Z5838 u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2343,(R (R Z6756 u68 68) u82 82),Z2343,Z2343⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z519 15),Z5166,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z6078,Z1366,Z1366⟩,⟨(R u113 Z2528 113),(R Z6988 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨(R Z720 u94 94),(R (R Z5341 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1522 u32 32),(R Z6258 u99 99),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u63 Z2814 63),(R Z7198 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4543 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z985,(R (R Z5606 u32 32) u96 96),Z985,Z985⟩,⟨(R Z2134 u106 106),(R Z6578 u99 99),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),(R (R Z7649 u98 98) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5007 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1268,Z5930,Z1268,Z1268⟩,⟨Z2360,(R (R Z6820 u68 68) u99 99),Z2360,Z2360⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z587 u44 44),Z5229,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1402,Z6124,Z1402,Z1402⟩,⟨(R u49 Z2549 49),(R (R Z7043 u82 82) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),(R (R Z5383 u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1730,Z6326,Z1730,Z1730⟩,⟨(R u49 Z2920 49),(R (R Z7240 u82 82) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4780,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1045,(R (R Z5728 u32 32) u96 96),Z1045,Z1045⟩,⟨Z2203,(R Z6662 u116 116),Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R Z7711 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5050,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1296,(R (R Z5988 u68 68) u94 94),Z1296,Z1296⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6873 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3359⟩,⟨⟨(R u79 Z645 79),(R (R Z5265 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1441 u96 96),(R Z6172 u82 82),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2670 u36 36),(R Z7108 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5420 u32 32) u87 87) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z6436,Z1885,Z1885⟩,⟨Z2965,(R Z7289 u82 82),Z2965,Z2965⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4211 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R Z5525 u106 106),Z934,Z934⟩,⟨(R Z2002 u40 40),(R (R Z6494 u94 94) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3015 u106 106),Z7430,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z276,(R (R Z4910 u32 32) u96 96),Z276,Z276⟩,⟨(R u24 Z1130 24),(R (R Z5800 u102 102) u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2303,(R (R Z6737 u68 68) u94 94),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z7839,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z499,(R (R Z5116 u32 32) u96 96),Z499,Z499⟩,⟨Z1330,Z6042,Z1330,Z1330⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6934,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3460⟩,⟨⟨Z694,(R Z5314 u87 87),Z694,Z694⟩,⟨(R Z1497 u94 94),(R (R Z6224 u82 82) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u118 Z2790 118),Z7169,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4522 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R Z5568 u106 106),Z972,Z972⟩,⟨Z2086,(R Z6538 u98 98),Z2086,Z2086⟩,⟨Z3068,(R Z7604 u99 99),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4968 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5849 u106 106),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2348,(R (R Z6763 u68 68) u82 82),Z2348,Z2348⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z543 79),Z5183,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,(R Z6090 u116 116),Z1376,Z1376⟩,⟨(R u113 Z2532 113),(R Z6997 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R u15 Z726 15),Z5350,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6270,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),(R (R Z7216 u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4550 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z989 24),(R (R Z5658 u32 32) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2143,(R (R Z6590 u99 99) u116 116),Z2143,Z2143⟩,⟨(R u108 Z3116 108),Z7663,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z406,(R (R Z5011 u32 32) u96 96),Z406,Z406⟩,⟨Z1283,(R Z5958 u68 68),Z1283,Z1283⟩,⟨Z2364,(R (R Z6835 u68 68) u94 94),Z2364,Z2364⟩,Z3317⟩,⟨⟨(R Z591 u44 44),Z5241,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1409,(R Z6132 u98 98),Z1409,Z1409⟩,⟨Z2594,(R (R Z7050 u82 82) u116 116),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R u79 Z752 79),(R Z5388 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1737,Z6348,Z1737,Z1737⟩,⟨(R u49 Z2930 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4802 u32 32) u87 87) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5735 u32 32) u96 96) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2214 u44 44),(R Z6690 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,(R (R Z7731 u94 94) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z5064 u102 102),Z455,Z455⟩,⟨Z1300,(R (R Z5996 u68 68) u99 99),Z1300,Z1300⟩,⟨(R (R Z2400 u102 102) u106 106),Z6889,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3376⟩,⟨⟨(R u79 Z656 79),(R Z5280 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1445 u96 96),(R Z6184 u82 82),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2700,(R Z7115 u116 116),Z2700,Z2700⟩,Z3661⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z6448,Z1912,Z1912⟩,⟨Z2980,Z7328,Z2980,Z2980⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5459 u32 32) u87 87) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z6458 u99 99),Z1923,Z1923⟩,⟨Z2989,(R Z7349 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4851 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R (R Z5744 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6708 u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3198 u54 54),(R (R Z7756 u98 98) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z475,Z5074,Z475,Z475⟩,⟨Z1305,(R Z6014 u68 68),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6900,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨Z671,(R Z5294 u106 106),Z671,Z671⟩,⟨Z1455,(R (R Z6194 u82 82) u98 98),Z1455,Z1455⟩,⟨(R Z2724 u54 54),(R (R Z7125 u94 94) u116 116),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4325 u32 32) u87 87) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,(R (R Z5537 u32 32) u96 96),Z951,Z951⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6504 u94 94),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7441 u94 94) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z290,Z4920,Z290,Z290⟩,⟨(R u24 Z1183 24),(R Z5807 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2318,(R Z6747 u68 68),Z2318,Z2318⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z509 u106 106),(R (R Z5145 u32 32) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1341,(R Z6058 u94 94),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z6972 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨Z706,(R Z5331 u102 102),Z706,Z706⟩,⟨Z1509,Z6244,Z1509,Z1509⟩,⟨(R u118 Z2801 118),(R (R Z7185 u82 82) u116 116),(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4532 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,Z5583,Z978,Z978⟩,⟨Z2107,(R Z6556 u98 98),Z2107,Z2107⟩,⟨Z3086,(R Z7639 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),Z4978,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1257,(R Z5886 u82 82),Z1257,Z1257⟩,⟨Z2353,(R (R Z6782 u68 68) u94 94),Z2353,Z2353⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5211 u32 32) u87 87) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z6104 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2537 113),Z7026,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5366 u32 32) u96 96) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2855 u87 87),(R (R Z7228 u82 82) u98 98),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4751,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2154,Z6616,Z2154,Z2154⟩,⟨(R u63 Z3138 63),(R Z7682 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z424 1),Z5035,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1289,(R Z5968 u68 68),Z1289,Z1289⟩,⟨Z2369,(R (R Z6844 u68 68) u98 98),Z2369,Z2369⟩,Z3326⟩,⟨⟨(R u108 Z610 108),Z5256,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1423,Z6148,Z1423,Z1423⟩,⟨(R u49 Z2609 49),Z7067,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3613⟩,⟨⟨Z758,(R Z5401 u106 106),Z758,Z758⟩,⟨Z1871,(R Z6410 u98 98),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4008 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,(R (R (R Z5463 u32 32) u87 87) u96 96),Z885,Z885⟩,⟨Z1942,Z6472,Z1942,Z1942⟩,⟨Z2995,(R Z7361 u98 98),Z2995,Z2995⟩⟩,⟨⟨Z251,(R (R Z4855 u32 32) u96 96),Z251,Z251⟩,⟨Z1081,(R (R Z5750 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u108 Z2278 108),(R (R Z6720 u68 68) u94 94),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3203 u54 54),(R (R Z7767 u98 98) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z484,(R (R (R Z5091 u32 32) u87 87) u96 96),Z484,Z484⟩,⟨Z1309,(R Z6026 u68 68),Z1309,Z1309⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6907 u82 82) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨Z686,Z5303,Z686,Z686⟩,⟨Z1490,(R Z6202 u82 82),Z1490,Z1490⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7134 u98 98) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4380 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u87 87),(R (R Z5541 u32 32) u96 96),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u104 Z2066 104),(R Z6520 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3049 127),Z7577,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4943 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1189 24),(R Z5817 u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2328,(R (R Z6752 u68 68) u82 82),Z2328,Z2328⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z513 15),(R Z5160 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1362,(R Z6066 u99 99),Z1362,Z1362⟩,⟨(R u113 Z2525 113),Z6981,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3493⟩,⟨⟨Z715,Z5335,Z715,Z715⟩,⟨Z1519,(R Z6252 u94 94),Z1519,Z1519⟩,⟨(R u118 (R Z2805 u102 102) 118),(R (R Z7193 u82 82) u99 99),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4540 u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z982 24),(R (R Z5602 u32 32) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2130 u106 106),(R Z6568 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),(R Z7644 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z354,(R Z4995 u106 106),Z354,Z354⟩,⟨Z1264,(R Z5918 u99 99),Z1264,Z1264⟩,⟨Z2357,(R Z6817 u68 68),Z2357,Z2357⟩,(R u63 Z3272 63)⟩,⟨⟨Z567,Z5223,Z567,Z567⟩,⟨Z1396,Z6118,Z1396,Z1396⟩,⟨(R u49 Z2543 49),(R Z7040 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3566⟩,⟨⟨(R u79 Z745 79),(R (R Z5370 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6314 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z7237 u82 82),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3800⟩⟩,⟨⟨⟨Z194,(R (R Z4773 u32 32) u96 96),Z194,Z194⟩,⟨Z1037,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1037,Z1037⟩,⟨(R Z2159 u44 44),Z6628,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5041 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z5982 u68 68),Z1293,Z1293⟩,⟨Z2384,(R Z6859 u68 68),Z2384,Z2384⟩,Z3352⟩,⟨⟨(R u15 Z622 15),(R (R Z5262 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1434,Z6166,Z1434,Z1434⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7098 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),Z5413,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1879,Z6420,Z1879,Z1879⟩,⟨(R u113 Z2956 113),(R Z7279 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4148 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,(R (R Z5510 u32 32) u96 96),Z889,Z889⟩,⟨Z1989,(R Z6484 u116 116),Z1989,Z1989⟩,⟨(R Z3012 u106 106),(R Z7412 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z270,(R Z4873 u102 102),Z270,Z270⟩,⟨Z1093,(R (R Z5796 u102 102) u106 106),Z1093,Z1093⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z6731 u68 68) u82 82),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u118 Z3217 118),Z7807,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z491,(R Z5106 u102 102),Z491,Z491⟩,⟨Z1317,(R Z6034 u82 82),Z1317,Z1317⟩,⟨(R Z2477 u44 44),(R (R Z6914 u82 82) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3454⟩,⟨⟨Z691,Z5311,Z691,Z691⟩,⟨(R Z1494 u94 94),(R Z6218 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u118 Z2781 118),(R Z7160 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4472 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u87 87),(R Z5558 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6532 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7587 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4950,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1198 24),(R Z5843 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2344,(R (R Z6758 u68 68) u82 82),Z2344,Z2344⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z525 15),(R Z5173 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1369,Z6080,Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3501⟩,⟨⟨(R Z721 u94 94),(R Z5343 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1525,(R Z6260 u99 99),Z1525,Z1525⟩,⟨(R u63 Z2815 63),(R (R Z7199 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4544 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R (R Z5607 u32 32) u96 96),Z986,Z986⟩,⟨Z2135,(R Z6580 u99 99),Z2135,Z2135⟩,⟨(R u108 Z3109 108),(R Z7651 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5008 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1273,(R Z5942 u116 116),Z1273,Z1273⟩,⟨Z2361,(R Z6825 u68 68),Z2361,Z2361⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z588 u44 44),Z5231,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1403,(R Z6126 u94 94),Z1403,Z1403⟩,⟨(R u49 Z2550 49),(R (R Z7044 u82 82) u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3578⟩,⟨⟨(R u79 Z749 79),(R Z5384 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1733 u36 36),Z6334,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2921 49),(R (R Z7242 u82 82) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4781,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1046,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1046,Z1046⟩,⟨Z2204,(R Z6664 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3163 127),(R Z7719 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5053,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1297,(R (R Z5990 u68 68) u98 98),Z1297,Z1297⟩,⟨(R Z2397 u106 106),(R (R Z6878 u68 68) u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3366⟩,⟨⟨(R u79 Z646 79),(R (R Z5266 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1442 u96 96),(R Z6174 u82 82),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2671 u36 36),(R Z7109 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩,⟨⟨(R u79 Z786 79),(R (R Z5424 u87 87) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1887,(R Z6438 u116 116),Z1887,Z1887⟩,⟨Z2968,(R (R Z7291 u82 82) u116 116),Z2968,Z2968⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z5533 u32 32) u96 96) u102 102),Z935,Z935⟩,⟨(R u104 Z2006 104),(R (R Z6496 u94 94) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3016 u106 106),(R Z7431 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z281,(R Z4912 u102 102),Z281,Z281⟩,⟨(R u24 Z1132 24),(R (R Z5801 u102 102) u106 106),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2312,(R (R Z6738 u68 68) u98 98),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z7841 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z502,(R (R Z5127 u32 32) u96 96),Z502,Z502⟩,⟨(R (R Z1335 u82 82) u94 94),Z6050,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6935 u94 94),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3462⟩,⟨⟨Z695,(R (R (R Z5316 u32 32) u87 87) u96 96),Z695,Z695⟩,⟨Z1499,(R Z6230 u82 82),Z1499,Z1499⟩,⟨(R u118 Z2792 118),(R Z7171 u116 116),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4524 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5571 u106 106),Z973,Z973⟩,⟨Z2087,(R Z6540 u98 98),Z2087,Z2087⟩,⟨Z3071,Z7611,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4970 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1205 24),Z5853,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2349,(R Z6767 u68 68),Z2349,Z2349⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z544 79),Z5186,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R Z6092 u116 116),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨(R u15 Z727 15),Z5351,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),(R (R Z7218 u82 82) u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4552 u32 32) u96 96),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z990,(R (R Z5659 u32 32) u96 96),Z990,Z990⟩,⟨Z2144,(R Z6598 u99 99),Z2144,Z2144⟩,⟨(R Z3119 u116 116),(R Z7664 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5022 u102 102) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1285,(R Z5960 u68 68),Z1285,Z1285⟩,⟨Z2365,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2365,Z2365⟩,Z3318⟩,⟨⟨(R u108 Z595 108),Z5246,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1410,(R Z6134 u99 99),Z1410,Z1410⟩,⟨(R u49 Z2595 49),(R Z7052 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R Z5389 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,Z6402,Z1783,Z1783⟩,⟨(R u49 Z2932 49),(R (R Z7249 u82 82) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4815 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u87 87),(R (R (R Z5736 u32 32) u96 96) u106 106),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u108 Z2218 108),(R Z6692 u116 116),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R (R Z7737 u98 98) u99 99),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z5066 u106 106),Z459,Z459⟩,⟨Z1301,(R Z5998 u68 68),Z1301,Z1301⟩,⟨Z2401,(R Z6890 u94 94),Z2401,Z2401⟩,Z3378⟩,⟨⟨(R u79 Z657 79),(R Z5281 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1446 u96 96),(R Z6186 u82 82),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u49 Z2712 49),Z7117,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3665⟩,⟨⟨(R Z810 u96 96),(R (R Z5447 u87 87) u106 106),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1918 u102 102),(R Z6450 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2981,(R Z7333 u98 98),Z2981,Z2981⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5460 u32 32) u87 87) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,(R Z6460 u99 99),Z1929,Z1929⟩,⟨Z2990,(R Z7352 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),(R (R Z5747 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2274 108),(R Z6713 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3199 u54 54),(R Z7758 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z478,(R (R Z5077 u32 32) u96 96),Z478,Z478⟩,⟨Z1306,(R Z6016 u68 68),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6902 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3432⟩,⟨⟨Z677,(R Z5296 u106 106),Z677,Z677⟩,⟨Z1466,(R (R Z6196 u82 82) u98 98),Z1466,Z1466⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7127 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,(R (R Z5538 u32 32) u96 96),Z952,Z952⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6510 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3025 63),(R Z7443 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4923,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1185 24),(R Z5810 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2319,(R (R Z6748 u68 68) u82 82),Z2319,Z2319⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5147 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1343,(R Z6060 u94 94),Z1343,Z1343⟩,⟨(R u49 Z2515 49),Z6974,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨Z708,Z5332,Z708,Z708⟩,⟨Z1510,Z6246,Z1510,Z1510⟩,⟨(R u118 (R Z2802 u102 102) 118),(R Z7190 u82 82),(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R (R Z4534 u32 32) u96 96),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z979,(R (R Z5587 u32 32) u96 96),Z979,Z979⟩,⟨Z2108,(R (R Z6558 u98 98) u116 116),Z2108,Z2108⟩,⟨(R Z3094 u44 44),(R (R Z7640 u94 94) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4980 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1259,Z5891,Z1259,Z1259⟩,⟨Z2354,(R Z6785 u68 68),Z2354,Z2354⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z557 79),(R Z5214 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,Z6106,Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R Z7031 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3557⟩,⟨⟨(R u79 Z742 79),(R (R Z5367 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6306 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2859,(R Z7230 u82 82),Z2859,Z2859⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4757 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z5720 u32 32) u96 96) u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2155,(R Z6618 u116 116),Z2155,Z2155⟩,⟨(R u63 Z3139 63),Z7684,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5036 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1290,(R Z5970 u68 68),Z1290,Z1290⟩,⟨Z2373,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2373,Z2373⟩,Z3327⟩,⟨⟨(R Z612 u68 68),(R (R (R Z5259 u32 32) u96 96) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1424,Z6156,Z1424,Z1424⟩,⟨(R u49 Z2610 49),(R Z7071 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R u15 Z759 15),(R Z5402 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z6412 u98 98),Z1873,Z1873⟩,⟨(R u113 Z2952 113),(R (R Z7261 u82 82) u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4078 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,(R (R Z5493 u87 87) u106 106),Z886,Z886⟩,⟨(R (R Z1948 u40 40) u54 54),Z6478,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2998,(R Z7366 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z262,(R (R Z4856 u32 32) u96 96),Z262,Z262⟩,⟨(R u24 Z1087 24),(R (R Z5751 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z6721 u68 68) u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u118 Z3208 118),(R Z7772 u99 99),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z485,(R (R Z5093 u87 87) u102 102),Z485,Z485⟩,⟨Z1311,(R Z6028 u68 68),Z1311,Z1311⟩,⟨Z2454,(R (R Z6908 u82 82) u99 99),Z2454,Z2454⟩,Z3443⟩,⟨⟨Z688,Z5308,Z688,Z688⟩,⟨Z1491,(R Z6204 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2738 113),(R Z7136 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩⟩,⟨⟨⟨Z35,(R (R Z4426 u32 32) u96 96),Z35,Z35⟩,⟨(R Z965 u87 87),(R (R Z5552 u102 102) u106 106),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z6522 u94 94) u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3051 127),(R (R Z7578 u94 94) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4945 u106 106),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1192 24),Z5824,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2340,(R (R (R Z6753 u68 68) u82 82) u94 94),Z2340,Z2340⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z517 15),(R Z5161 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1363,(R Z6068 u99 99),Z1363,Z1363⟩,⟨(R u113 Z2526 113),(R (R Z6982 u94 94) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R Z718 u94 94),Z5336,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1520,(R Z6254 u98 98),Z1520,Z1520⟩,⟨Z2806,(R Z7194 u82 82),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4541 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z983 24),(R (R Z5604 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2131 u106 106),(R Z6570 u99 99),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3100 108),(R Z7646 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1265,(R Z5919 u99 99),Z1265,Z1265⟩,⟨Z2358,(R (R Z6818 u68 68) u94 94),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨Z576,(R (R Z5224 u32 32) u96 96),Z576,Z576⟩,⟨Z1397,Z6120,Z1397,Z1397⟩,⟨(R u49 Z2544 49),(R Z7041 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3569⟩,⟨⟨(R u79 Z746 79),(R (R Z5371 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6316 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4775 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1043,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1043,Z1043⟩,⟨(R Z2162 u44 44),Z6658,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7696 u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5047,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1294,(R Z5984 u68 68),Z1294,Z1294⟩,⟨Z2390,(R (R Z6860 u68 68) u116 116),Z2390,Z2390⟩,Z3353⟩,⟨⟨(R u15 Z634 15),(R (R Z5263 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1435,Z6168,Z1435,Z1435⟩,⟨Z2656,Z7106,Z2656,Z2656⟩,Z3639⟩,⟨⟨(R u15 Z765 15),Z5414,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1880,Z6426,Z1880,Z1880⟩,⟨(R u113 Z2958 113),(R Z7282 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4209 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5514 u106 106),Z917,Z917⟩,⟨Z1990,Z6490,Z1990,Z1990⟩,⟨Z3013,Z7419,Z3013,Z3013⟩⟩,⟨⟨Z272,(R Z4886 u106 106),Z272,Z272⟩,⟨(R u118 Z1112 118),(R (R Z5797 u102 102) u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2295,(R Z6735 u68 68),Z2295,Z2295⟩,⟨(R u118 Z3220 118),(R Z7812 u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z496,(R Z5108 u106 106),Z496,Z496⟩,⟨Z1318,(R Z6036 u82 82),Z1318,Z1318⟩,⟨(R Z2478 u40 40),(R Z6916 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456⟩,⟨⟨Z692,Z5312,Z692,Z692⟩,⟨(R Z1495 u94 94),(R Z6220 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u118 Z2783 118),Z7162,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5561,Z970,Z970⟩,⟨Z2083,(R (R Z6534 u98 98) u99 99),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7593 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4954 u87 87),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1201 24),(R Z5845 u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2345,(R (R Z6760 u68 68) u82 82),Z2345,Z2345⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z531 15),(R Z5174 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1371,Z6086,Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z6991 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨(R Z722 u94 94),(R Z5345 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1526 u32 32),Z6262,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u63 Z2820 63),(R Z7201 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4546 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z987 24),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2141,(R Z6586 u99 99),Z2141,Z2141⟩,⟨Z3110,(R Z7656 u99 99),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5009 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1274,(R Z5943 u116 116),Z1274,Z1274⟩,⟨Z2362,(R (R Z6826 u68 68) u116 116),Z2362,Z2362⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z589 u44 44),Z5234,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1404,(R Z6128 u94 94),Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R Z7047 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3579⟩,⟨⟨(R u79 Z750 79),(R Z5385 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1735 u36 36),(R Z6338 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2927 49),(R (R Z7244 u82 82) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3830⟩⟩,⟨⟨⟨Z218,Z4783,Z218,Z218⟩,⟨Z1048,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1048,Z1048⟩,⟨(R Z2210 u44 44),Z6670,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),(R (R Z7727 u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5059,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1298,(R (R Z5992 u68 68) u98 98),Z1298,Z1298⟩,⟨(R Z2398 u102 102),(R Z6880 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3370⟩,⟨⟨(R u79 Z647 79),(R (R Z5267 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1443 u96 96),(R Z6176 u82 82),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2672 u36 36),Z7112,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3649⟩,⟨⟨(R u79 Z788 79),(R Z5431 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R Z6440 u116 116),Z1894,Z1894⟩,⟨Z2977,Z7303,Z2977,Z2977⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4256 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,(R (R Z5534 u32 32) u96 96),Z939,Z939⟩,⟨(R u104 Z2007 104),(R (R Z6498 u94 94) u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3017 u106 106),(R (R Z7434 u94 94) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z284,(R Z4914 u106 106),Z284,Z284⟩,⟨(R u24 Z1135 24),(R Z5802 u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2313,(R Z6742 u68 68),Z2313,Z2313⟩,⟨(R u63 Z3241 63),(R Z7850 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z506,(R (R (R Z5139 u32 32) u96 96) u102 102),Z506,Z506⟩,⟨(R (R Z1336 u82 82) u94 94),Z6052,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6960 u94 94),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3463⟩,⟨⟨Z697,Z5327,Z697,Z697⟩,⟨Z1505,(R Z6232 u82 82),Z1505,Z1505⟩,⟨(R u118 Z2794 118),(R Z7176 u82 82),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4526 u32 32) u96 96) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5574,Z974,Z974⟩,⟨Z2096,(R Z6546 u98 98),Z2096,Z2096⟩,⟨Z3073,Z7629,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z328 79),(R Z4972 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5864,Z1235,Z1235⟩,⟨Z2350,(R Z6771 u68 68),Z2350,Z2350⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z550 79),Z5189,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,Z6098,Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R Z7000 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3525⟩,⟨⟨(R u15 Z728 15),(R (R Z5352 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6282 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),(R Z7223 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨Z152,(R (R Z4593 u102 102) u106 106),Z152,Z152⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5660 u32 32) u96 96),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2145,(R Z6600 u99 99),Z2145,Z2145⟩,⟨Z3124,Z7666,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R Z5024 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1286,(R (R Z5962 u68 68) u82 82),Z1286,Z1286⟩,⟨Z2366,(R (R Z6838 u68 68) u94 94),Z2366,Z2366⟩,Z3320⟩,⟨⟨(R u108 Z601 108),(R (R Z5247 u32 32) u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1414,(R Z6136 u99 99),Z1414,Z1414⟩,⟨(R u49 Z2596 49),(R Z7057 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3596⟩,⟨⟨(R u79 Z754 79),Z5392,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z6404,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2940 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4827 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u87 87),(R (R (R Z5737 u32 32) u96 96) u106 106),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u108 Z2219 108),Z6698,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3183,(R Z7744 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z463,Z5069,Z463,Z463⟩,⟨Z1302,(R Z6000 u68 68),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6891 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z658 79),(R Z5284 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R Z6188 u82 82),Z1447,Z1447⟩,⟨(R u49 Z2717 49),(R (R Z7118 u94 94) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6452 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2984,(R Z7334 u99 99),Z2984,Z2984⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26890 ok26890)
