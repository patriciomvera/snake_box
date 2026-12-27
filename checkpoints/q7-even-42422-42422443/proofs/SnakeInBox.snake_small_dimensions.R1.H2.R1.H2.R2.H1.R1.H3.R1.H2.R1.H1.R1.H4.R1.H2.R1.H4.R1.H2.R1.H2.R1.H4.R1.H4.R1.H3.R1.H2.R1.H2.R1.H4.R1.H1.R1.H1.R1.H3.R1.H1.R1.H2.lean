import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783715955829489692) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 7600923335263932383260) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045651) (lf 9127362568) (lf 64327672045651) (lf 64327672045651)) (lf 8121131065)) (node (node (lf 756683911430455428) (lf 954870336271843392) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611226252) (lf 7084369473998944649260) (lf 11611226252) (lf 11611226252)) (node (lf 1810645) (lf 1062940778772611108) (lf 1810645) (lf 1810645)) (lf 8657969217)) (node (node (lf 10134659219) (lf 774698308798349328) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 8043645207327418089526) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577781959) (lf 1062940778772856870) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 85837127663781805736230924) (lf 1080959575597105176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503843527) (lf 74773166325768) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 129756465823826) (lf 16040943791) (lf 16040943791)) (lf 3178861))) (node (node (node (lf 1204363) (lf 864783498371137576) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 9298239962830412316700) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785941) (lf 828739301008506892) (lf 121510330785941) (lf 121510330785941)) (lf 16846119099)) (node (node (lf 24740957888517) (lf 963886881576763476) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 8855392013067104190508) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 97861903990820) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 10182981046451145187332) (lf 7896071233846752313360) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1126004372998013082) (lf 9298113878533520130106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1080992019110461608) (lf 134151828045866) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)) (node (node (lf 221199) (lf 1080969471201902616) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 9932890132) (lf 14698537163) (lf 14698537163)) (node (lf 140753663541484) (lf 1062950674377506872) (lf 140753663541484) (lf 140753663541484)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 837765199141748782) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237576) (lf 7084387486198430908456) (lf 127555698237576) (lf 127555698237576)) (node (lf 135254360342678) (lf 828739301813977100) (lf 135254360342678) (lf 135254360342678)) (lf 141304224719085)) (node (node (lf 5301739535) (lf 756683904919994384) (lf 5301739535) (lf 5301739535)) (node (lf 16443187349) (lf 8043618181331607306286) (lf 16443187349) (lf 16443187349)) (node (lf 1925315) (lf 127550328700964) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 14429642887) (lf 864776894657298456) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 8855419045659984740416) (lf 516143) (lf 516143)) (node (lf 62129722712109) (lf 12348686392) (lf 62129722712109) (lf 62129722712109)) (lf 3457359)) (node (node (lf 2214830097) (lf 138546787581976) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 778300) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 120952453726276) (lf 16846315699) (lf 16846315699)) (lf 89619861536784))) (node (node (node (lf 13355835527) (lf 981884785264377910) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 8043744278822639026216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126020867820175514) (lf 129752305074196) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105595)) (node (node (lf 44531361882121) (lf 6862891436130552741904) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 9298086850338686091310) (lf 135801968418983) (lf 135801968418983)) (node (lf 6778560549) (lf 97867675353126) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 14698111123) (lf 1134999473395925016) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 8043744303011894837332) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 14093533252) (lf 139104127590573) (lf 139104127590573)) (lf 3277149)) (node (node (lf 1368227) (lf 6862972507520915324956) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 990900776048754758) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1135041812513980628) (lf 107213926793240)))) (node (node (node (node (lf 155655) (lf 878307490923020316) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 9298023790048298139676) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158293) (lf 129751499767816) (lf 64327135158293) (lf 64327135158293)) (lf 8389615731)) (node (node (lf 5033517067) (lf 981891934036115520) (lf 5033517067) (lf 5033517067)) (node (lf 15839109260) (lf 7822257251347178405932) (lf 15839109260) (lf 15839109260)) (node (lf 1810589) (lf 11945787428) (lf 1810589) (lf 1810589)) (lf 2105585)) (node (node (lf 12013723795) (lf 7895990169053459496976) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 8855392018564662329398) (lf 105565532897448) (lf 105565532897448)) (node (lf 1908841) (lf 9002920926362240368678) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 121506840682645) (lf 927841584031383576) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 909832137216704520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 134155183489116) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 1597587) (lf 1134999476013858856) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 7600833269868454576168) (lf 57728185999369) (lf 57728185999369)) (node (lf 120960574963860) (lf 747674507984289804) (lf 120960574963860) (lf 120960574963860)) (lf 68727732019261)) (node (node (lf 9731940491) (lf 981902377450422358) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 9298122878036193493036) (lf 12550856883) (lf 12550856883)) (node (lf 942187) (lf 990893079265738788) (lf 942187) (lf 942187)) (lf 3293453)) (node (node (lf 14295474325) (lf 9298023783451228373008) (lf 14295474325) (lf 14295474325)) (node (lf 68723839311931) (lf 7896134310629814681664) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 93463857627178) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 778255) (lf 963883575726948376) (lf 778255) (lf 778255)) (node (lf 14698504331) (lf 1044916484390510612) (lf 14698504331) (lf 14698504331)) (node (lf 7852679251) (lf 111055641018428) (lf 7852679251) (lf 7852679251)) (lf 3441021))) (node (node (node (lf 81373256810629) (lf 954858784151683107) (lf 81373256810629) (lf 81373256810629)) (node (lf 90068884478223274941366282) (lf 8855301938875533361192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167513) (lf 76971183210508) (lf 5839167513) (lf 5839167513)) (lf 1153060609606975708)) (node (node (lf 5301985295) (lf 837748699420622864) (lf 5301985295) (lf 5301985295)) (node (lf 16376021140) (lf 7600923345159537033262) (lf 16376021140) (lf 16376021140)) (node (lf 1597603) (lf 115454224498724) (lf 1597603) (lf 1597603)) (lf 3490077)) (node (node (lf 3825410069) (lf 85769960259608) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 7896161339924160348238) (lf 1564847) (lf 1564847)) (node (lf 13429734148749317144620) (lf 557116) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293521)) (node (node (lf 4362346513) (lf 7084306414808068325404) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 14764728412) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 1098999263142838340) (lf 68727597867123) (lf 68727597867123)) (lf 774708755769425936))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 8855419032465845207080) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133398294557) (lf 81368424349716) (lf 51133398294557) (lf 51133398294557)) (lf 2056439)) (node (node (lf 79724190736521) (lf 6346436645261274316816) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 954858786567913518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134156258181349) (lf 108862791794726) (lf 134156258181349) (lf 134156258181349)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 864785690750451736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 9298140914424935563348) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 16375513156) (lf 1957999) (lf 1957999)) (lf 3195235)) (node (node (lf 10773348923201055662114) (lf 7895990175650529263644) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 133605361377491) (lf 1062964968028889170) (lf 133605361377491) (lf 133605361377491)) (lf 8121147479) (lf 107215269134360)))) (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 927827293198991388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7852433477) (lf 1062924286098374664) (lf 7852433477) (lf 7852433477)) (lf 16980599027)) (node (node (lf 11476770955) (lf 107215269593152) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 7822284272944942678060) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980353181) (lf 13288128548) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 14161436819) (lf 9297942718657935556624) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 7600923351756606799930) (lf 67623924949035) (lf 67623924949035)) (node (lf 13282196222757368004648) (lf 11408998442) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 100063611633688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15570878600) (lf 1062954524547579912) (lf 15570878600) (lf 15570878600)) (node (lf 62129722695761) (lf 97861904138290) (lf 62129722695761) (lf 62129722695761)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 864785697394393132) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 9297933724652820332584) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761367) (lf 9395732492) (lf 1761367) (lf 1761367)) (lf 68726792364093)) (node (node (lf 9731940485) (lf 1135024766928781398) (lf 9731940485) (lf 9731940485)) (node (lf 16308986035) (lf 9298239971626505338924) (lf 16308986035) (lf 16308986035)) (node (lf 1990885) (lf 108856349261860) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 1677910035) (lf 9298113855443775946768) (lf 1677910035) (lf 1677910035)) (node (lf 35738221912093) (lf 7896161332227578953792) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906726091) (lf 11945934898) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 1319055) (lf 1080980466318344216) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 111057050353700) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 134148203774012) (lf 7718199347) (lf 7718199347)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 1080959579020197934) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 7896134297435675148328) (lf 129204361732267) (lf 129204361732267)) (node (lf 189121772027928) (lf 1098959680723779604) (lf 189121772027928) (lf 189121772027928)) (lf 1056891)) (node (node (lf 13892722831) (lf 963849490866044944) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 8855301942174068244526) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 1098999263142838308) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 3959660571) (lf 837761893560287256) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 8043744299713359953998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 14093533244) (lf 139104396091627) (lf 139104396091627)) (lf 3277145)) (node (node (lf 12953329809) (lf 756690507358601244) (lf 12953329809) (lf 12953329809)) (node (lf 130855776862350) (lf 16375513183) (lf 130855776862350) (lf 130855776862350)) (node (lf 13724918087124272316500) (lf 9003002015344788996178) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 864780748316999696))) (node (node (node (lf 9739988966106397196292) (lf 1080966176089964602) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 1134999473396580392) (lf 59927477723179) (lf 59927477723179)) (node (lf 12839492372788973043740) (lf 1044916484390289428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1958079)) (node (node (lf 87970662170764) (lf 7822176171160722800656) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558553) (lf 9298122879135705120814) (lf 35737953558553) (lf 35737953558553)) (node (lf 6912794663) (lf 127554489745446) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 51129237020685) (lf 94566053412888) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 8855419057754612645974) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 13556645962) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 9127100424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880279) (lf 117658683621400)))) (node (node (node (node (lf 1138823) (lf 1134996726765027356) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9298113862040845713436) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995510293) (lf 9002956938666584981512) (lf 51132995510293) (lf 51132995510293)) (lf 16846315739)) (node (node (lf 13624369291) (lf 963883580894396494) (lf 13624369291) (lf 13624369291)) (node (lf 855780147877691534) (lf 9298023798844391161900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2097372) (lf 14764703780) (lf 2097372) (lf 2097372)) (lf 3318163)) (node (node (lf 46731190542357) (lf 7822257235954015617040) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257833) (lf 115460130095146) (lf 15638257833) (lf 15638257833)) (lf 3408193)) (node (node (lf 990879889489035404) (lf 927847081589604376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175328519692063694914) (lf 909804096918732812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507192107241) (lf 990893079265771576) (lf 132507192107241) (lf 132507192107241)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 1080958479508570156) (lf 2483134469) (lf 2483134469)) (node (lf 127555698237606) (lf 8043564134837543878696) (lf 127555698237606) (lf 127555698237606)) (node (lf 135804116164807) (lf 127552744914956) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672121417788)) (node (node (lf 11610988677) (lf 1135039058432458864) (lf 11610988677) (lf 11610988677)) (node (lf 8929061901273685835922) (lf 8855256906177794457646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990887) (lf 129749620326436) (lf 1990887) (lf 1990887)) (lf 3424531)) (node (node (lf 5838659591) (lf 774704900767711256) (lf 5838659591) (lf 5838659591)) (node (lf 11658630518499585654812) (lf 8043744292016778559552) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15772246187) (lf 12348522552) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 1237135) (lf 1135024762163740696) (lf 1237135) (lf 1237135)) (node (lf 15839346828) (lf 12819185706) (lf 15839346828) (lf 15839346828)) (node (lf 16443662515) (lf 1098993765584617532) (lf 16443662515) (lf 16443662515)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 8043735271623384268840) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357895706) (lf 9932668948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007711)) (node (node (lf 13892706439) (lf 1134986279256260624) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 7896134300734210031662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 93469628776486) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 10537361547) (lf 963862685005709336) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922744) (lf 8855419053356566134862) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726061) (lf 16375513148) (lf 15906726061) (lf 15906726061)) (lf 3473755)) (node (node (lf 303139) (lf 7822194192156302082076) (lf 303139) (lf 303139)) (node (lf 184723389923344) (lf 115455096930372) (lf 184723389923344) (lf 184723389923344)) (lf 16443662549) (lf 1134996725959720976))) (node (node (node (lf 11342520455) (lf 927847087293972544) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 7822203208151649861676) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832853149) (lf 9003001981259928535060) (lf 14832853149) (lf 14832853149)) (lf 8658067569)) (node (node (lf 3422724115) (lf 9297915697060171284496) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 9298239972726016966702) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257863) (lf 91264028999718) (lf 15638257863) (lf 15638257863)) (lf 3195187)) (node (node (lf 85837127537679366701088780) (lf 864786790262095896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027664488512300269574) (lf 1135039055815180400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 15570108496) (lf 16175194343) (lf 16175194343)) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 7822257242551085383708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933445) (lf 93467615510536) (lf 5704933445) (lf 5704933445)) (lf 16577650871) (lf 138549404860440))))) (node (node (node (node (node (lf 155653) (lf 819744752848519196) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 7822284264148849655836) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995624981) (lf 9127460872) (lf 51132995624981) (lf 51132995624981)) (lf 8121032761)) (node (node (lf 1138699) (lf 963875884313002048) (lf 1138699) (lf 1138699)) (node (lf 15839109290) (lf 819749698234925100) (lf 15839109290) (lf 15839109290)) (node (lf 16980353237) (lf 11408850980) (lf 16980353237) (lf 16980353237)) (lf 17249050865)) (node (node (lf 10403094675) (lf 6862972500923845558288) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 16577781927) (lf 7748542329347709157414) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 86322065875085) (lf 95665565057048) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165191) (lf 860280996443275272) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 134154512400466) (lf 16040911055) (lf 16040911055)) (lf 3244397))) (node (node (node (lf 1335435) (lf 927833893154439208) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1134992876326813724) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470319253) (lf 76969840771084) (lf 134704470319253) (lf 134704470319253)) (lf 2072701)) (node (node (lf 9887652990688889487364) (lf 1080980466318344227) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11289920815357227327522) (lf 954857687056285740) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 876645) (lf 101159096746020) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 10537312403) (lf 8043645186436697161744) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 9298239979323086733370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 93463052255274) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 778267) (lf 105561169854488) (lf 778267) (lf 778267)) (node (lf 15772278987) (lf 801722103908155412) (lf 15772278987) (lf 15772278987)) (node (lf 140753663541480) (lf 1098979471933341752) (lf 140753663541480) (lf 140753663541480)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 864786796906020910) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9297996775047603634216) (lf 1400875) (lf 1400875)) (node (lf 135254360244374) (lf 7748461250260765179916) (lf 135254360244374) (lf 135254360244374)) (lf 141304224719069)) (node (node (lf 3154239499) (lf 774698303697911824) (lf 3154239499) (lf 3154239499)) (node (lf 12349489300) (lf 8855274920576303972398) (lf 12349489300) (lf 12349489300)) (node (lf 1925283) (lf 129749620391972) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 14429905047) (lf 927827290380009496) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1080969471739166784) (lf 1581247) (lf 1581247)) (node (lf 68727060930661) (lf 127555697705016) (lf 68727060930661) (lf 68727060930661)) (lf 3490127)) (node (node (lf 4362346525) (lf 6346436651858344083484) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 1564740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 990907372917112900) (lf 16309182643) (lf 16309182643)) (lf 107212047581200))) (node (node (node (lf 11208417415) (lf 1080963977066709046) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 8855401018067335692328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126020317460381850) (lf 134150351650836) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105591)) (node (node (lf 10035172900632860393480) (lf 7084252365015470014480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 7896161322331974303790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 12550627467) (lf 783720896249823256) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 8855401042256591503444) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 14764703812) (lf 15906676909) (lf 15906676909)) (lf 3318163)) (node (node (lf 1400995) (lf 7084333436405832597532) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 1044943972181205062) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023543) (lf 95668450738200)))) (node (node (node (node (lf 155659) (lf 927831143905607708) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 7822347314543632957468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241820741) (lf 134149546344456) (lf 6241820741) (lf 6241820741)) (lf 8389615707)) (node (node (lf 80396297311661228071944203) (lf 1080969474624847936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 8855274919476792344620) (lf 1433647) (lf 1433647)) (node (lf 16980353181) (lf 12348489764) (lf 16980353181) (lf 16980353181)) (lf 17248952513)) (node (node (lf 14161207443) (lf 8043564121643404345360) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 954863184614424630) (lf 1531963) (lf 1531963)) (node (lf 66528037642341) (lf 8707854085975643488294) (lf 66528037642341) (lf 66528037642341)) (lf 3440955)) (node (node (lf 121506840682637) (lf 954863182198259736) (lf 121506840682637) (lf 121506840682637)) (node (lf 15637995657) (lf 909801897895477256) (lf 15637995657) (lf 15637995657)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 783720904101576748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 7822194198753371848744) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 134154714497172) (lf 93467883945996) (lf 134154714497172) (lf 134154714497172)) (lf 68727329366109)) (node (node (lf 10537246859) (lf 981902379597906006) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 8855419034664868462636) (lf 12282388627) (lf 12282388627)) (node (lf 106994141370981130044981282) (lf 1062950674377408548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 14295408773) (lf 7896161305839299887120) (lf 14295408773) (lf 14295408773)) (node (lf 33539064438813) (lf 8043708263219759530048) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181262891) (lf 990885382684442666) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 86441664369572614215221262) (lf 981897974504865816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1062930883168428052) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 5369266236) (lf 7852679219) (lf 7852679219)) (lf 3506557))) (node (node (node (lf 1105927) (lf 954858789453594670) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 864783495485456424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120885273) (lf 9932406804) (lf 8120885273) (lf 8120885273)) (lf 1153060609606910172)) (node (node (lf 9731956875) (lf 864770297587499024) (lf 9731956875) (lf 9731956875)) (node (lf 16376070292) (lf 7822284274044454305838) (lf 16376070292) (lf 16376070292)) (node (lf 8929278100447367282850) (lf 120952453726244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 3825410057) (lf 1134992876326060056) (lf 3825410057) (lf 3825410057)) (node (lf 1581121) (lf 8043735292514105196622) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314407980) (lf 13288128572) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162451)) (node (node (lf 10805813393) (lf 7822176177757792567324) (lf 10805813393) (lf 10805813393)) (node (lf 130855776895174) (lf 15570821224) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727597867109) (lf 1062977062656868420) (lf 68727597867109) (lf 68727597867109)) (lf 783715955024183312))) (node (node (node (lf 13745036271623) (lf 927843788759089210) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 981877085797302312) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605853) (lf 1098959680723976212) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 88520417976457) (lf 6420223621556246741008) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 9298113871936450363438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 111061815083046) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 1286173) (lf 927836086473162776) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 1080980466855444564) (lf 1728707) (lf 1728707)) (node (lf 7584211051) (lf 13288210502) (lf 7584211051) (lf 7584211051)) (lf 3228003)) (node (node (lf 88255274378863047984037892) (lf 8043564128240474112028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410953375891) (lf 666607514057605128) (lf 120410953375891) (lf 120410953375891)) (lf 8121147447) (lf 113260637044760)))) (node (node (node (node (lf 1204357) (lf 1080953531236483100) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704818709) (lf 945830694041976840) (lf 5704818709) (lf 5704818709)) (lf 16980599019)) (node (node (lf 13624254603) (lf 1135012670153392192) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 7896071249239915102252) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 13556596772) (lf 778331) (lf 778331)) (lf 3219847)) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 7822284280641524072506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044840) (lf 11409063978) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326269)) (node (node (lf 990879889489084564) (lf 864793387331960856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15570878600) (lf 1062924286098661384) (lf 15570878600) (lf 15570878600)) (node (lf 13577380161132323242088) (lf 101159633649720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277173))) (node (node (node (lf 2483101701) (lf 878307491996762156) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 7600842277067709333544) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839151175) (lf 9395798028) (lf 5839151175) (lf 5839151175)) (lf 114852675792889672658419804)) (node (node (lf 95118293082253) (lf 1080983768276009050) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619585683) (lf 1135001672419835948) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876163) (lf 111055640952868) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 1677910023) (lf 963849493148254224) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311917) (lf 8855392024062220468288) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906726059) (lf 11946033202) (lf 15906726059) (lf 15906726059)) (lf 3211591)) (node (node (lf 1564833) (lf 116556286296088) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 127550328922148) (lf 15906611341) (lf 15906611341)) (node (lf 16577896691) (lf 1062958370958917692) (lf 16577896691) (lf 16577896691)) (lf 3408255))) (node (node (node (lf 4764917767) (lf 95665565057059) (lf 4764917767) (lf 4764917767)) (node (lf 102815948431499) (lf 8043708250025619996712) (lf 102815948431499) (lf 102815948431499)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (lf 1056863)) (node (node (lf 11745222795) (lf 981863889643962384) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 864786794020339758) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 1062977062656868388) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 6107144219) (lf 864783491727163416) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 8855401038958056620110) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175177963) (lf 14764703804) (lf 16175177963) (lf 16175177963)) (lf 3359067)) (node (node (lf 1319057) (lf 9297915703657241051164) (lf 1319057) (lf 1319057)) (node (lf 1071970524325265550) (lf 6375997500) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936101522781798484) (lf 9003074072938827055186) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 864770297789153296))) (node (node (node (lf 9740061023700435124228) (lf 102265521111098) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 6862972516317008347180) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832853205) (lf 1098959680724041748) (lf 14832853205) (lf 14832853205)) (lf 1153058960071049406)) (node (node (lf 87970662170760) (lf 7895963147455695224848) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023607) (lf 8855419035764380090414) (lf 66524816023607) (lf 66524816023607)) (node (lf 108203214782563847118569510) (lf 129753513033766) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457327)) (node (node (lf 51131384569877) (lf 1135001672419213336) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 981902374564741206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927759) (lf 120959835799626) (lf 7449927759) (lf 7449927759)) (lf 3424615)) (node (node (lf 30239724216359) (lf 7822239228152575868956) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 74770817515528) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247) (lf 117660831105048)))) (node (node (node (node (lf 1204359) (lf 774711505823563816) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045589) (lf 81373255860236) (lf 64327672045589) (lf 64327672045589)) (lf 16846315707)) (node (node (lf 13624500363) (lf 1080977171206242382) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 927836089292013612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1802400) (lf 15570108452) (lf 1802400) (lf 1802400)) (lf 3326211)) (node (node (lf 10182981046451145187346) (lf 9297996761853464100880) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 855786745484361882) (lf 9298086856935755857978) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175145189) (lf 120957688315946) (lf 16175145189) (lf 16175145189)) (lf 3440961)) (node (node (lf 270363) (lf 954868679756480536) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 945832893937762316) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419347177) (lf 101160439021624) (lf 141303419347177) (lf 141303419347177)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 94568939716652) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 9297942731852075089960) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (lf 114852565098911132447113276)) (node (node (lf 11611119757) (lf 138549404860536) (lf 11611119757) (lf 11611119757)) (node (lf 12416606357) (lf 819750797746552878) (lf 12416606357) (lf 12416606357)) (node (lf 1892547) (lf 134148203708452) (lf 1892547) (lf 1892547)) (lf 3490067)) (node (node (lf 12282159251) (lf 783712100156669976) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 8855401031261475225664) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 12348588088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244363)) (node (node (lf 855771900466610318) (lf 1135026961187029016) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 129757137682572) (lf 909820589593149482) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880275) (lf 111056043720772) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 11208302727) (lf 11208302727)) (node (lf 129205167022219) (lf 8855392010868080934952) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510733439179) (lf 9932767252) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 13892968591) (lf 6198808649475800924176) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 8043708253324154880046) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693605) (lf 765703200144965670) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 12550643867) (lf 981877083783626776) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922720) (lf 981897976518230094) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175177957) (lf 13288128580) (lf 16175177957) (lf 16175177957)) (lf 3490139)) (node (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 120952655151172) (lf 1728595) (lf 1728595)) (lf 16980549861) (lf 89620666875928))) (node (node (node (lf 9731907717) (lf 927847081589628992) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723149) (lf 8043564137036567134252) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832853205) (lf 11140382756) (lf 14832853205) (lf 14832853205)) (lf 8658067521)) (node (node (lf 5570207763) (lf 6420241635954756255760) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 1135002771931463726) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638257831) (lf 909818389160493094) (lf 15638257831) (lf 15638257831)) (lf 3227955)) (node (node (lf 85837127663781805736280084) (lf 927837185984806936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 630578720997998600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 15838576720) (lf 16175194319) (lf 16175194319)) (lf 3211625)) (node (node (lf 88859811120685952352403462) (lf 8855274910680699322396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852433491) (lf 97865662087176) (lf 7852433491) (lf 7852433491)) (lf 66528440393833) (lf 138551552344088))))) (node (node (node (node (node (lf 286725) (lf 837759151358033948) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 8855301932278463594524) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135158341) (lf 120955406614536) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950943288)) (node (node (lf 2885787659) (lf 963877535526600768) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303820) (lf 7084387488397454164012) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832803997) (lf 93462515236900) (lf 14832803997) (lf 14832803997)) (lf 2105597)) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 864791192066850870) (lf 12416639145) (lf 12416639145)) (node (lf 15503777959) (lf 8117477210822571278374) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 121506572230797) (lf 1135002771930857496) (lf 121506572230797) (lf 121506572230797)) (node (lf 15503909063) (lf 12818907144) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 127558113624156) (lf 16040911023) (lf 16040911023)) (lf 3342701))) (node (node (node (lf 1597579) (lf 981877088682983464) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 6420241649148895789096) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206549) (lf 76971182948364) (lf 134705007206549) (lf 134705007206549)) (lf 68727732084845)) (node (node (lf 9887652997285959254020) (lf 116561319755860) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 9298113870836938735660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942181) (lf 101160438923300) (lf 942181) (lf 942181)) (lf 3440907)) (node (node (lf 14295408787) (lf 8855301925681393827856) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026797) (lf 1135009369001230394) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255283307) (lf 990885382684377130) (lf 8255283307) (lf 8255283307)) (lf 3178821)) (node (node (lf 778263) (lf 1135012667535654936) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 828743701672427540) (lf 13893197963) (lf 13893197963)) (node (lf 140753663525096) (lf 9002956965054864048184) (lf 140753663525096) (lf 140753663525096)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 878307492130979886) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 7822284270745919422504) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108003719927611542) (lf 9002839847275296391180) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527069)) (node (node (lf 5301723147) (lf 783705503086870544) (lf 5301723147) (lf 5301723147)) (node (lf 16376070322) (lf 837765196256067630) (lf 16376070322) (lf 16376070322)) (node (lf 1990851) (lf 134148203773988) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 13745439023113) (lf 954848888546885656) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 9298239982621621616704) (lf 1564859) (lf 1564859)) (node (lf 62129722662957) (lf 129754720993336) (lf 62129722662957) (lf 62129722662957)) (lf 3211601)) (node (node (lf 2214797329) (lf 6420223628153316507676) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929432590) (lf 778308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 1062964968028782660) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734172510832263184))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 963862687287787560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 828743699860488212) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 10035389081661512728588) (lf 7822122127965194256400) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 8043735274921919152174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443580645) (lf 11140562982) (lf 16443580645) (lf 16443580645)) (lf 3424553)) (node (node (lf 14698111115) (lf 819749693805658136) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 9298122900026426048596) (lf 680003) (lf 680003)) (node (lf 16980484269) (lf 15570108484) (lf 16980484269) (lf 16980484269)) (lf 3514795)) (node (node (lf 1466531) (lf 7600842270470639566876) (lf 1466531) (lf 1466531)) (node (lf 120410953392339) (lf 1062958370959122502) (lf 120410953392339) (lf 120410953392339)) (lf 8121147507) (lf 102265520603160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963859940924637212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 7896134290838605381660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7852499029) (lf 74771354583048) (lf 7852499029) (lf 7852499029)) (lf 8389615675)) (node (node (lf 9597722763) (lf 1080971125838446656) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 9297996777246626889772) (lf 25841409253391) (lf 25841409253391)) (node (lf 16980353237) (lf 491556) (lf 16980353237) (lf 16980353237)) (lf 2105537)) (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 8855401025763917086774) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 97867943788586) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)) (node (node (lf 121506572181645) (lf 981884780365135896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1900742) (lf 105012487913480) (lf 1900742) (lf 1900742)) (node (lf 62129856946257) (lf 134156257230956) (lf 62129856946257) (lf 62129856946257)) (lf 3482023))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378424328) (lf 8043555127638289121320) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1098999269653364884) (lf 765688906493804556) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727329366077)) (node (node (lf 11610988683) (lf 1080981569252753494) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 9298140892434703007788) (lf 16308953267) (lf 16308953267)) (node (lf 1892581) (lf 1098979471933243428) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 954848892909928580) (lf 8855391997673941401616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860077) (lf 927847084408291392) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040960235) (lf 101167015591986) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 1319067) (lf 113257751363608) (lf 1319067) (lf 1319067)) (node (lf 15906611403) (lf 1564708) (lf 15906611403) (lf 15906611403)) (node (lf 7986896947) (lf 115454224400444) (lf 7986896947) (lf 7986896947)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 963865988708352046) (lf 1006706695) (lf 1006706695)) (node (lf 102816082665643) (lf 9298023796645367906344) (lf 102816082665643) (lf 102816082665643)) (node (lf 8120868889) (lf 81368424153108) (lf 8120868889) (lf 8120868889)) (lf 1139548161054703836)) (node (node (lf 9731956871) (lf 927820693310210064) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 990907372917112868) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 84626873552489231146975240) (lf 774711497837576216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806208975238779568160) (lf 8855392031758801862734) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788191944845590572) (lf 13556596796) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277139)) (node (node (lf 12953329821) (lf 7895963154052764991516) (lf 12953329821) (lf 12953329821)) (node (lf 113813011087502) (lf 15570108511) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727597867093) (lf 1099005860212703300) (lf 68727597867093) (lf 68727597867093)) (lf 837759150552727568))) (node (node (node (lf 22541129293831) (lf 954865386523361338) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403964965) (lf 1080956277599633448) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718556701) (lf 945837291111743508) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 720655664502898824) (lf 6715371526736136437776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 8043744282121173909550) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 11140726822) (lf 7047274535) (lf 7047274535)) (lf 3391789)) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221260487139394) (lf 9298239993616737894484) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584211047) (lf 120959567364166) (lf 7584211047) (lf 7584211047)) (lf 3260771)) (node (node (lf 10773348921001831055364) (lf 8855220867485170778140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605092909203) (lf 81372987424776) (lf 133605092909203) (lf 133605092909203)) (lf 7986896983) (lf 113262784528408)))) (node (node (node (node (lf 1335429) (lf 89620667629596) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8855392004271011168284) (lf 1384489) (lf 1384489)) (node (lf 7852433429) (lf 990866690986770440) (lf 7852433429) (lf 7852433429)) (lf 16980599003)) (node (node (lf 11476787339) (lf 1135014321366990912) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 8855301941074556616748) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 655396) (lf 778327) (lf 778327)) (lf 3227907)) (node (node (lf 15944596496403) (lf 819734305072136208) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124558541550600218) (lf 8855301948771138011194) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196226605860028456) (lf 111062083518506) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3350935)) (node (node (lf 990879889489084556) (lf 954865381221548056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1900680) (lf 76972189581324) (lf 1900680) (lf 1900680)) (node (lf 13577380161132323242064) (lf 909828284765143096) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3309941))) (node (node (node (lf 4630585349) (lf 963864889196724268) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 7822203205952626606120) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426781003799) (lf 9395896332) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658419772)) (node (node (lf 10537279629) (lf 1135026963804553306) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 7084369475098456277038) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876131) (lf 5369200676) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 3691192343) (lf 9298122862643030704144) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 954868682172563520) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 127555295051826) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 1269911) (lf 1135023662652096536) (lf 1269911) (lf 1269911)) (node (lf 15839494346) (lf 129749620613156) (lf 15839494346) (lf 15839494346)) (node (lf 16846332147) (lf 1062960569982206012) (lf 16846332147) (lf 16846332147)) (lf 3441023))) (node (node (node (lf 4765048839) (lf 95668451344430) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 927833890268758056) (lf 129205167038635) (lf 129205167038635)) (node (lf 51133398278219) (lf 101165002326036) (lf 51133398278219) (lf 51133398278219)) (lf 1007735)) (node (node (lf 13892706443) (lf 1080943082922508304) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258007) (lf 9298023799943902789678) (lf 65424633258007) (lf 65424633258007)) (node (lf 7047258149) (lf 1099005860212703268) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 6107389979) (lf 927833887449874456) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 963883578008715342) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980484331) (lf 15570108476) (lf 16980484331) (lf 16980484331)) (lf 3391835)) (node (node (lf 1581217) (lf 7084324429206577840156) (lf 1581217) (lf 1581217)) (node (lf 62127843434513) (lf 127550328922172) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936103172250566740) (lf 9003074085033454960744) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 878307490117713936))) (node (node (node (lf 9740061028098481635332) (lf 1135009371618508858) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 7084333445201925619756) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810651) (lf 8117513229723985657876) (lf 1810651) (lf 1810651)) (lf 2105473)) (node (node (lf 87970662154376) (lf 8043537100045640073232) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772715033) (lf 981880384332185646) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040927463) (lf 134151559610406) (lf 16040927463) (lf 16040927463)) (lf 3522863)) (node (node (lf 51131384569869) (lf 819750793317302296) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 9298140915524447191126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449731119) (lf 14093533264) (lf 7449731119) (lf 7449731119)) (lf 3506535)) (node (node (lf 30239724199943) (lf 819740902141902876) (lf 30239724199943) (lf 30239724199943)) (node (lf 1744981) (lf 74771354386440) (lf 1744981) (lf 1744981)) (lf 16577781975) (lf 131954482479128)))) (node (node (node (node (lf 1335431) (lf 819747502097350696) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 963856090218020892) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135043605) (lf 666609715228344332) (lf 64327135043605) (lf 64327135043605)) (lf 16846250203)) (node (node (lf 1155085) (lf 113262784872526) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 9298086849239174463532) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 17181671584) (lf 15838576676) (lf 17181671584) (lf 17181671584)) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 7600923328666862616592) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078634) (lf 8855392020763685584954) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241449) (lf 127554758180906) (lf 15638241449) (lf 15638241449)) (lf 3473729)) (node (node (lf 270351) (lf 963875879145439256) (lf 270351) (lf 270351)) (node (lf 12175328513094792527882) (lf 1062926485121916940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837160) (lf 945857082321043512) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 1135001675037114412) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 7084369471799921393704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135254360342726) (lf 134149814779916) (lf 135254360342726) (lf 135254360342726)) (lf 114852675792886373586534460)) (node (node (lf 6346382602072256233604) (lf 138551552344184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443187379) (lf 7084387489496965791790) (lf 16443187379) (lf 16443187379)) (node (lf 1892515) (lf 115454224400420) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 14429642899) (lf 819740897712504856) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 963875881427320896) (lf 516155) (lf 516155)) (node (lf 1941613) (lf 108863999754296) (lf 1941613) (lf 1941613)) (lf 3293515)) (node (node (lf 1318945) (lf 131949449314328) (lf 1318945) (lf 1318945)) (node (lf 15839494284) (lf 1062942977796333610) (lf 15839494284) (lf 15839494284)) (node (lf 16577880243) (lf 1098989367538040900) (lf 16577880243) (lf 16577880243)) (lf 92369916026920))) (node (node (node (lf 13355786375) (lf 864791194952532022) (lf 13355786375) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 954855488033030184) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510733373595) (lf 120956211920916) (lf 121510733373595) (lf 121510733373595)) (lf 909407)) (node (node (lf 1187857) (lf 6346382602065745772560) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8855364992568851546158) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564549) (lf 7453250308979743342630) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 14698127515) (lf 1080956277062172696) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 9298140911126400680014) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175177901) (lf 13556596804) (lf 16175177901) (lf 16175177901)) (lf 3539291)) (node (node (lf 352291) (lf 8855211860285916020764) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 909835982755938374) (lf 50033618231379) (lf 50033618231379)) (lf 16980549845) (lf 107212852920344))) (node (node (node (lf 11342520453) (lf 927848738507571264) (lf 11342520453) (lf 11342520453)) (node (lf 11068532865973856059404) (lf 783720901215895596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16980353243) (lf 91263491948580) (lf 16980353243) (lf 16980353243)) (lf 8658034801)) (node (node (lf 5570453523) (lf 7084324422609508073488) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 7600923349557583544374) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040911047) (lf 990883183661121574) (lf 16040911047) (lf 16040911047)) (lf 3277107)) (node (node (lf 85837127663781805736280076) (lf 954858784151683096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 666607518017028104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 16375513168) (lf 16175194287) (lf 16175194287)) (lf 3260777)) (node (node (lf 100617059377319) (lf 837755300651417628) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704933397) (lf 101164197019656) (lf 5704933397) (lf 5704933397)) (lf 8121147509) (lf 756694358065217564))))) (node (node (node (node (node (lf 90119) (lf 864780749122306076) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 864776898415689756) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734814781461) (lf 127552476479496) (lf 46734814781461) (lf 46734814781461)) (lf 2056315)) (node (node (lf 5033271307) (lf 981890282822516800) (lf 5033271307) (lf 5033271307)) (node (lf 129753983303820) (lf 7600896322462261133356) (lf 129753983303820) (lf 129753983303820)) (node (lf 2072797) (lf 93463857414180) (lf 2072797) (lf 2072797)) (lf 17249050817)) (node (node (lf 14161191059) (lf 7822203192758487072784) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 927841586850152502) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266164902) (lf 8707773021182350671910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 14430036103) (lf 891817738707189768) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 129757136912476) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 1335443) (lf 1080956280485314600) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 7084324435803647606824) (lf 57727112224777) (lf 57727112224777)) (node (lf 134155184283858) (lf 91268860657676) (lf 134155184283858) (lf 134155184283858)) (lf 68727732084829)) (node (node (lf 95117487743115) (lf 1135023665269669972) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920815357025861650) (lf 8855401020266358947884) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942183) (lf 945857082320945188) (lf 942183) (lf 942183)) (lf 3260685)) (node (node (lf 10537312389) (lf 864770301345923088) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 7822347334334842257472) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 1062942977796046890) (lf 7315742795) (lf 7315742795)) (lf 3195205)) (node (node (lf 516111) (lf 954876376337989656) (lf 516111) (lf 516111)) (node (lf 15772377291) (lf 891794096455729172) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 108856349327420) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 927837191689322542) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 7896071247040891846696) (lf 58827831894059) (lf 58827831894059)) (node (lf 8120885333) (lf 990868890009960460) (lf 8120885333) (lf 8120885333)) (lf 1153060609606975724)) (node (node (lf 3154239495) (lf 819734300642705424) (lf 3154239495) (lf 3154239495)) (node (lf 134152768077972) (lf 9297996778346138517550) (lf 134152768077972) (lf 134152768077972)) (node (lf 1990819) (lf 111056043720740) (lf 1990819) (lf 1990819)) (lf 3391773)) (node (node (lf 1677893641) (lf 1080949679992307736) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 1135012667536113728) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 134152767569976) (lf 68727060930605) (lf 68727060930605)) (lf 3244369)) (node (node (lf 4362346521) (lf 6862945485923151052828) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644899552838074382) (lf 778320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 1098993765584617540) (lf 2007157) (lf 2007157)) (lf 756694357259911184))) (node (node (node (lf 13356032135) (lf 864793393975787578) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9298122875837170237480) (lf 1417261) (lf 1417261)) (node (lf 68725718605909) (lf 7748461254658811691028) (lf 68725718605909) (lf 68725718605909)) (lf 2105535)) (node (node (lf 10035389081661512728584) (lf 9297861653864642740240) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 8855392014166615818286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 11140628518) (lf 16443613413) (lf 16443613413)) (lf 3162411)) (node (node (lf 14698373275) (lf 837764092583575576) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 8855419056655101018196) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167084) (lf 15838576708) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162467)) (node (node (lf 10773096719422698307588) (lf 7822203199355556839452) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211795902611) (lf 1062960569982378058) (lf 118211795902611) (lf 118211795902611)) (lf 8121147495) (lf 105564055535640)))) (node (node (node (node (lf 1106053) (lf 963877533110681628) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 8043708243428550230044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241820693) (lf 990866690986704904) (lf 6241820693) (lf 6241820693)) (lf 8255135803)) (node (node (lf 10403029131) (lf 105564055994432) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 7600923344060025405484) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832803997) (lf 557092) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 14161240211) (lf 783705508053106704) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1080963974181027894) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282160193960349040680) (lf 101166478721066) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 720662262378037388) (lf 1080963973643681816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1622152) (lf 945830694914506760) (lf 1622152) (lf 1622152)) (node (lf 62129856913489) (lf 828760191998033970) (lf 62129856913489) (lf 62129856913489)) (lf 3506545))) (node (node (node (lf 872488965) (lf 837764099630121004) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 774711502937882664) (lf 101716168335497) (lf 101716168335497)) (node (lf 134155184283796) (lf 101164465455116) (lf 134155184283796) (lf 134155184283796)) (lf 68727329235005)) (node (node (lf 95117487743109) (lf 117660831383638) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550824083) (lf 1080958476622889004) (lf 12550824083) (lf 12550824083)) (node (lf 1925349) (lf 4563894308) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 1237015) (lf 954842293893496848) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 9298086860234290741312) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 11945869362) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 1319063) (lf 1135020364117164056) (lf 1319063) (lf 1319063)) (node (lf 14832722061) (lf 778276) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 129749620391996) (lf 8255332403) (lf 8255332403)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 981880387217866798) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 7822347321140702724136) (lf 96218878664843) (lf 96218878664843)) (node (lf 189124053745748) (lf 990873288056274964) (lf 189124053745748) (lf 189124053745748)) (lf 1153060609204256988)) (node (node (lf 11745239183) (lf 954842291477086224) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 8043645202929371578414) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 1098993765584617508) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 1269787) (lf 819747494782369816) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 9298113889528636407886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314358828) (lf 655420) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211609)) (node (node (lf 1319069) (lf 8855193845887406506012) (lf 1319069) (lf 1319069)) (node (lf 130855776895118) (lf 15838576735) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724936103172250681444) (lf 1099008059235991620) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 864770297587589136))) (node (node (node (lf 22541666230281) (lf 981886984287633466) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 9298239969427482083368) (lf 33538124898317) (lf 33538124898317)) (node (lf 1567320846287716436) (lf 990873288056537108) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2023615)) (node (node (lf 79724123619464) (lf 7084306408210998558736) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 8855401021365870575662) (lf 35737953558569) (lf 35737953558569)) (node (lf 7986798631) (lf 120957419880486) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 33537050976269) (lf 1080958476085461016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459212463387459588) (lf 1135023662652391508) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584211023) (lf 127556637229126) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 10773348923200854310916) (lf 783712105122873372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929188018558074372242) (lf 666607516205088776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986798679) (lf 116561319460888)))) (node (node (node (node (lf 1597573) (lf 107212853674012) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 954848890963263516) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 1098953083654275080) (lf 64327672045637) (lf 64327672045637)) (lf 16980598971)) (node (node (lf 11476885643) (lf 954876381639639118) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 864785694508711980) (lf 131403384971431) (lf 131403384971431)) (node (lf 778319) (lf 14093533220) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 15944596496389) (lf 7084387473004291375120) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816351084699) (lf 864793391090106426) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175145191) (lf 11409162282) (lf 16175145191) (lf 16175145191)) (lf 3375425)) (node (node (lf 990878240020267148) (lf 1135009369000722456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 12818939916) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323209296) (lf 945857082320977976) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 981879287706239020) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 7895990182247599030312) (lf 101166412513416) (lf 101166412513416)) (node (lf 65426780905495) (lf 120955675049996) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658288700)) (node (node (lf 11611021453) (lf 131954482544752) (lf 11611021453) (lf 11611021453)) (node (lf 133603213598867) (lf 7822239238048180518958) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925351) (lf 120952453562404) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 5838675991) (lf 756690501989793816) (lf 5838675991) (lf 5838675991)) (node (lf 68723570745373) (lf 9298113881832055013440) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846250155) (lf 129754318340146) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 1269903) (lf 981902372551442456) (lf 1269903) (lf 1269903)) (node (lf 14765605004) (lf 12819152934) (lf 14765605004) (lf 14765605004)) (node (lf 16443662547) (lf 129749620490300) (lf 16443662547) (lf 16443662547)) (lf 3473791))) (node (node (node (lf 9597689991) (lf 95665565229102) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 7896161319033439420456) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357961242) (lf 9932603412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007727)) (node (node (lf 11745222791) (lf 79172890460176) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7822347324439237607470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 1099008059235991588) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 10537361555) (lf 954855485616750616) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 9298122896727891165262) (lf 106115624272032) (lf 106115624272032)) (node (lf 139104127639725) (lf 15838576700) (lf 139104127639725) (lf 139104127639725)) (lf 3440987)) (node (node (lf 1335331) (lf 7600833263271384809500) (lf 1335331) (lf 1335331)) (node (lf 184725470322766) (lf 129749620613180) (lf 184725470322766) (lf 184725470322766)) (lf 16980549875) (lf 107212048367632))) (node (node (node (lf 9731907719) (lf 927847081589604387) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723173) (lf 7600842279266732589100) (lf 59927477723173) (lf 59927477723173)) (node (lf 16980353243) (lf 9002956945263654748180) (lf 16980353243) (lf 16980353243)) (lf 8658067577)) (node (node (lf 1204243) (lf 756683910288834576) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 1080959576134516782) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577798375) (lf 7453286337776762372134) (lf 16577798375) (lf 16577798375)) (lf 3162419)) (node (node (lf 85835946946058649289785356) (lf 837765192095219736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 1135024762164019286) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 14764703824) (lf 16175194347) (lf 16175194347)) (lf 3539303)) (node (node (lf 56628540203047) (lf 7084387479601361141788) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241820755) (lf 91268592222216) (lf 6241820755) (lf 6241820755)) (lf 16577781943) (lf 13087211544)))) (node (node (node (node (lf 1597575) (lf 837761900606865448) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 9298122869240100470812) (lf 57728185999399) (lf 57728185999399)) (node (lf 134705007206611) (lf 9395535884) (lf 134705007206611) (lf 134705007206611)) (lf 16846250171)) (node (node (lf 24740957921293) (lf 1135020366734786638) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664227982) (lf 8043735273822407524396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2097312) (lf 16375513124) (lf 2097312) (lf 2097312)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 7822284257551779889168) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998078618) (lf 954865383637680186) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175145129) (lf 129753781469226) (lf 16175145129) (lf 16175145129)) (lf 3506497)) (node (node (lf 778273) (lf 981890277923356696) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 747678908379611156) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507124990184) (lf 990893079265837112) (lf 132507124990184) (lf 132507124990184)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 819750800632234030) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 819747499211669544) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211594469526) (lf 801717703512834060) (lf 118211594469526) (lf 118211594469526)) (lf 139105067245805)) (node (node (lf 3154255887) (lf 702640708586242064) (lf 3154255887) (lf 3154255887)) (node (lf 16443138197) (lf 7600896323561772761134) (lf 16443138197) (lf 16443138197)) (node (lf 1990891) (lf 120952453627940) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 12282159239) (lf 837755296490422296) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9298122889031309770816) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 111063023042616) (lf 68727060930667) (lf 68727060930667)) (lf 3359055)) (node (node (lf 2214830105) (lf 1135039055815114776) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 12819300408) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 115454224498756) (lf 16846315731) (lf 16846315731)) (lf 94568939282476))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 9298113868637915480104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126020867820241050) (lf 127553281785876) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 115457138689183988937637950)) (node (node (lf 44531361898509) (lf 6420169578360718196752) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 927837188803641390) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 8707628905994274553894) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 12550627475) (lf 92367030124568) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 1135020364117508174) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 655428) (lf 16980484325) (lf 16980484325)) (lf 3244381)) (node (node (lf 417827) (lf 774704905868115996) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 945864779774967878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16443547861) (lf 94568939094040))) (node (node (node (lf 11342585993) (lf 954868685058244672) (lf 11342585993) (lf 11342585993)) (node (lf 130303739125901) (lf 9297942734051098345516) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832853149) (lf 909818389160312868) (lf 14832853149) (lf 14832853149)) (lf 8658034753)) (node (node (lf 82814444134824463330082835) (lf 7822194185559232315408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 7822284278442500816950) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 1062940778772791334) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 85837127663780156267462668) (lf 981880382318559256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430101703) (lf 105012487553032) (lf 14430101703) (lf 14430101703)) (node (lf 16040943823) (lf 120960372670546) (lf 16040943823) (lf 16040943823)) (lf 3309929)) (node (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995625029) (lf 9127297032) (lf 51132995625029) (lf 51132995625029)) (lf 8121131113) (lf 774708756574732316))))))
set_option maxRecDepth 524288 in
private def p21463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e343a046f38f1a1bca3b4c79b0ed11a6e3cd869a8f0f1e9c3d247558f4e1d52384c7a70e111bb63d386ec8ed71ec43b546a58f621a923a9c7b10ea51cfe3d8873e8e0f1ec438346ff8f621bfa3bbc7870f251d863c387608ea31e1c3a8475f8f2e1d7a3a3c7970e8d1cee3cb873a8e9f1e843a747458f421d12366c79f0d991a3e3cf868e8e971e7c3a5465f8f6e197a3bac7bb0cbd1dce3d9865e8edf1ee432f476d8f6a197a3b5c7af0cbd13ce3bb84f28ed31dcc27947678eea13ca255c76d09551b463b584aa8d9f1da425546cd8ece12aa35dc76f095506ae36781aa8d731b440d546a58d9a06aa07fc6bb01fd1a6e35c80fe81171a94045400d8d36003234ac69500191a3e347800c9c33076426b8e1886270cf41894315867a0c5222bc49308ad0f1e24b83c6878b125c1e2439b86c60e6a1cfc363073d0e661b1839887c70d941f14ddb8826376a30bc3450c2d39be0f08e6e947f078c51f4e69868a39a273bc36b1ced38d62828e349ca714ac7294e4b83a2392a6ffc35f1bfd380e26d8e029c430d8471045a58692169239cc3450e710a6e1a4829a84bb078c12e426183c6098212fc1e304bd0eae1b483aa85cb0d1c17242e9868e0ba2175c34705d50c8e1a28322863b0d1418e431b868a0c6a108c1e10421084e0f0821284c7078c13143f386d60fca105c1e104150b8e1a382e285cf0d1c17342b983ca0ae2132c1e304c90e261b3838887e30dac1f8435986860d621abc34306ad39fe2bd8dec9cc70d9c73f44c983c6398a00fc4c9003d38061a38e009d23327c20e8c8e9d1f15f42d14e8d81e6017c10746c38f361b0a745c11f1ca339441b946e58f361b92380c79b0e013a260378bfc9d0f1744742c3731d071cb43ca4e8181f2264273fc0670a0a0e2206bc0d701a600aa1b9c35f06e530de62e8d5302de30da6e1c3fb082a104463643ef86d60fba51ec4091b851b2e39186ca84f705ec13d81788c2f185c18e49878af215dc26547998f361e624a7c987147a254c179894e947b0bfc17c8a3c930f0c0417b82fd130d39f627d85209cf7016c02280809ba331e46e484071ba126461af803f023a39441b943ef8b860fba17ac2f5132139e62fa83850885360e6b48c63080e360a1f7c11107dd2c1652e89b300de24ba51fc3690a72132a00fc4bb003e084218fc345063d0bd617a82fb05e228fa17aca4b05ea2c124c8c99112be0bbc4d14e77820e0fc273ac017003e0202739c045025a39c600d80809cdf016c10845038a0613fc3394e6d849a0c72152c1df05492c7e50b8b1f064e2cd2735c27b183d39a630b831e9ccf0dac1f747718efe1a863b186a0841b078427d820c8d3b02fc14944ef89de16b416984ab03f21a743b84321868a0c82732c15b0329398e29c809b04c539860e580b301e10a7e1a4829e9cbf0d0c0e683569cbb16142c084ca86df0d7c1b74e5b83ba02141254e598d12127a72bcc55028e2ff272ac6790c6d394e0ee808904950dd626c83748e5b1d8c39646bf8ec61afa728c72f0d831c543604def8a0a37ba0ccc3430d1a0662727c68d093939362b88341017e0a42725c0cf01e1392633d83509c8f0d7c26c83709b7b135c6de4e458dce1b4a721c1d31c5d38fe3468e3e8def051c20a811c81eb1e7c37b40ef81ea06c40774e41828e316271fc1d5093d38f671e84df09b6373a71eccc309ae331271dcc8f0432339a16bc33f05ad1a7e34f87269c7300d41b84e3786ce018406d83889c6b0b6c6f742b5805637cc15a82e69c671c5c377c7b10ddd1b1e0a38c4b0432314a309c7a70d8d18463098611099538c60e88e2f819e03ca716cc9519da0864601420f83c2083a6f7c1e11bdd0d761a1835c9c5713942904e2982a61162713c57103e60a4a327c0db0c9d38961a2861f0aee19ca0ccc1d506b9065e0cb81ad0331388e26a81ec9c4313c402a837c9c3f37840398e1d8daa1a7e3d0869e9c3715f42d04e1984ee07ba70bc7830dad38561138de0805f00bc07080a29c2712ac3c0879f0ecd380e0ec80391c05384629385489c1f076413481ee9c1b14a413985489c1702f40c18187037538261b8854d1c0f1ca43c1c7970f05381631685d28d2f1a5c3c985d29c0709e40f74e018bf2050c17347378e6e1e7c39241eb8076077413584e103d537fe26e803f083a0dd26fec4df03dd37ee2fc8143088137e608f86d90d7b1e1c35e4df78af6168230ac1b1035e0a7c33682e88b4b15f414f454f8c2a117a2a5c0910179128e2a784a30a95167e2cf86650b491ce630f831c8dc7040c08081ba8c9f161c1e7429d86920a72326c64d0cc2193a34ec69d0dc51cd63b187348e631e7c39b46918d221cc2002c005000637da373c79f0dcd1cce39987389b7b18b42a6477b8c5a36f23a6c6970e991a4e349877a9bef0c342d582a68dfb1a5c37e47338d261cca6fac7370f3e1e0239ec6790b2d1b863d086e085330d2414c46998d321cf236fc79f0dbd1bee37d86e98f2e1ba2359c78d0d65050609e8141005537ce09f813b00550d6e1a1835a9be302fc0734def80ce08426f6c3a1079d37ae38387b10f450d4e19d83529bd3027c0714de784e6320a6f2c1af036a06526f1c1b1036e06526f0c1d903d5377e6ab85911aa9377602f80630375376e1fc840b18e937661af841306dd09c613d82711855375e13882771905) (ReplayFast.packedGroup 6 0x232a7ccc34706923e5e282806704253e5625b801904253e4627080411f213bc677881ee9f270224295839e9f233e1c0f745cf8db21ddc2e74ab5956a0be44bc4f8f8b6e17827c6c1110b860ae2000c0010006077437d81de96072d0c17c8b0295072a5c1788a829f173e1c0f64f8986aa3e1e36d872d06e13e16048825c9f0716c407e83649f0307bc2e887770db13dfe2db8e769efb0d1c1a4820b80b6082a7bdc33d0c1a1daa796c1b1036e3cb237fc6ff0e2d3af634081c91d793de6020836d1eef3b1c6f0429b83c6078414d45c187da11122dec5c10b793dd63068638849f00ac06b824e9ee700f40f34e6b8d1239aa7b8c29d053e094410084ca9edf198c2214f6d8cca127a7b5c1d31cb13da60d883ce9ecf00cc11184df00ea3d9670e81ec9ec7013c01a80750d3e0dba7b0c1670c42117a753c0cb019a00aa743c6851d4d1e6e3cd8e8705210c4e0a8860d0625393e0ea8e4e9dbb17dc1754e3183a6127a2c2c337048a3b7200fc1d1019e007c2c28e309ebf171c1644f5d8446326a7adc4e106e53afe5fe8d43044e322a00fc1d1003e0c0c1ab4e4b9be600ac15582e6803f3afc725809103c6033c0e8835b0cc2199414f801f1c62010c02d8e6f005612dc7ad826302be0abc18f4f5b816e392a7acc5eb05f218127abc2f9026a17ac16c4f55987209e464d4f53985e09e46454f5182861112085c10f021606ea2c2c29d053219942c2835d060e0c0c7374f4f8c16119c72a4485839e121424d4f4d874e118277ec2610afe3bf27a5c0b501dd3d262c380db07a13d1e6468c3104d63442307c325048a183a7a2c3251ddd3d0e18a8f3f06a53d0618a8f3f8e121c6279ec0911e7714cc1304f3981760a22726c1c91c9a1a04377871705213cde02180bc9e6b0f942204f278b0e3c9a799c60b0c713cc605d8e649e5f04dc0d54f2d8176063a795c14308853ca606b829e9e4f036c14f4f258c9e132471443a9875205942304f238902126a78fc3a11e3d3c86364817a9c7338e40734f1f8cc2199478ec461036e0f3a787c6630cca3c3a758ceb102f93c6e346849e9e33011c2a54f179d6218da78ac0470179093e127829c9e270cf438386a5062604bc15082e69e23054c22b46cf8d261b3a787c1fd053e06e41744f0d849a38a606d8e289e171cbc1b84f098d261c9a783c37f07a13c1630f825506413bae1a28eea9e0701146f8802a9e0337c40404eff836e03ca77ec539079d0e4e6f783929df7057423c81949df313241da4ef7823205e277ac35302fa3bce364871e9de33b1c1b94edb9af609dc64a47af8d121eba0acc1511db5055e0ab815900553b6e1978eda8c97198c334864a8f0b1aac3c24eef848a3442776c5f10ce53bae30d831f0b7b16f43394ee98d160d6a773c57504953b9634986d48d331a6435d4ee38c3e0c824a7c0bf0ae2253a770c3350cf60d4a75dc24d0cc2199419081b71d753b7e33583209dbb054476dc60d06293b663448dfc9daf19ec76ac3530c723b4e3c387189da3147c1ca448b8d0a122a1e1c39707853b3e34284871cd5160614c829f0b02098a766cc951d971384764c04106da07b4763c6dd0e5d3b1637786ac9d8737cc1744ec18c42118a75fc07f1c6102be05780a700553af61a98e8701c93aee126829c9d731e442ca4eb78ea61b1275ac51f0b3d3ace1d583b89d631b2c3d64eaf80fe03ba756c0d101e5183e0aa860f06293aae02d820e9d5313ec107448b839e122c24e4ea7890e1272752c15d08c13a8e0a9846b1d43182c22c4e9f9c2e153274ec0b501e137f60e78dfc9d37059c31084609d3304640bd4e9786fe0f4433684429d2b070c749c68106a53a1e35a871e9d07033c14e4e7f81a239fa736c78b0b2d175674185d48f231c843c84e6b83a61272724c4111a750f760a9860b07ba115a71cc73f0d5938a62c3829c9b8715d41494d839b86360a711cc010822302a35bc0e70d6e165a3a6c74d0e55383e30584569c17088464d4e09816a06426fec489093937c602b8059037537a627185209bb306ac3b7494f81ca165435bc6b70f211eee2bd83d08f73006404047b789ba3a1a3dac37f08851d6e305875a8f67030407347b1991e137464f47af8aba386a3d3c09d01dd1e9631b84d70c711e860238e0a856b0d1c15a44ef86be38220edc1db09dd1bde01886f68f3f137c702479b838237a23cbc2771cd51a761a0869c8f270d2473642f5929e0bd23c6c33b1c910dd61af83748ecb0d7c71c47638d1616823adc4931c5118560d986148e4700f46fe439d89be383a1aac1d91c45079e0ec81e685230cec1aa424b86820a420eec1dd049509260ee824886fb07246f8436186c20df216cc33f05b107e60ed81f883f7076c0fd429386820a4a153c363073907b60ec81ec83d307640f441ef83b207ba0efc1df054d0a8e0ef82a286a30cec1a8434f86760d3a1a6c33b06990dc61af837087c300fc6ec436d86be0db21b2c36507c10de61b0837886f70d841bd43df86ca0f7a22cc49308b10f0e24b83c28d731c8c35c47218e461c82388c7230e211c1639187048deb1c8c37a46b78e461ada0d5c765035503fe3b280fe8d931d9436447438eca1d0a38ac7650eb51ad63b286b4801b1c5400647138e2a1c4a36ec7150db91aae38a86aa8d471c5435147498ec61d22354c7630d511e2e3c6878a8e83)) (q (ReplayFast.packedGroup 6 0x3ba808c2b1202141c623a845ea0170c74805831ea0df06e4078506d837203ca835c52d0acd41a6154831ea0cf07840f282e489eb13d4290457f8b0615fa832c2b1063d418e4ee83351561418603f8e42a0bf0c1c0cc505d808e04b2541c36b06ce10f2540ca811505416e0f2836b0b86132a039c1fd0c2901360268072a0b30c1c1ac47e18fbe1f842655057855a0b9a82ac1410885414e2e68636a077110c81d843ca0a30254130504f83e208e2825c51b20953a367558e8ca09b04640bf41d583aa3962825c55b0b3d41261548e00a02f050c1754581a02e1602823c1fd04713a760e58e9ca08b0aa4164504388ea1262820c1ad08bd2c3e17f82f1161d40fe18282caa07b120424c503b827a0fc281cc1fd060a08e23b8c1b505d50b5e09a82d680a301443b88fb2a06f02c46f950358c4a1daa819c16702be0fc2818c14305d140be02081ec9f5701047d5502d835e110a815c1af093d40a60e19027866a1e32799c7550e313ac60a98eb11e653d96019804f03033d94039417f82fe066c0c046f781f21bda812c41d1de138de7318e370531408e18089a0a043059c19142dd80ce083a031c06305b9405e06990168dff19fc0e386fea03f0f94213501d80b601641754fdb801e3f6a80dc60b0ed50b7616e821089df00d427746ff9eae1bfc1a84aa395460bfc548496585e625925fac03117e940662408e4ea02f024414c47718ee201ca80ac0210179404e01a80730d3f1a7c3b2501182b60c7a807c1cb031d3c2678483709387293419b89c8814b05bc4e1400b823e002c052500d9462270c19a8a26a017025c13044a58b6212923cdc1c90f35093e14d824e9ee339747b842b5898a0ad2801c5f120053de62708f789eab3d546c54ff58822401a35ec1d90d793e6e1a08f9a87bb11a41ee4e278682389a1aec68b06b904fe09f8ff49c2b00cc70a45c18be21702189c32f06253b860e18ee09df7073c77d472383b21c8a79ec27f1e793dfe2118f7ea01340248058875064e2062805c329066a2012804c86711260cbc403500789ba0dca802c58104b9400e26384c5028200ac1c384429e5717e4795500189ea13dc33942d78bd60b5a7ffc24d1f913ff60ae845e9ff7073c24d4ff98cda19ac2e289869fef123c23f83f080c301840dd4ff584060ba27aecebf045308a47ae4ff3819215d41e347f39c661a723f8c7f10fe6132a7f8c1c30392071c45f457f8afe132a78fc47507423c7c24e81ad0362118433583ce9fdf03041ea856f07893fb62dc85e09fd702441314f8383a603c247fca2b00de23fa219c4331f050fce2db83f29bf300f46fc81ec9fd314241c64ee59dca07b27f3c09104c13ee67dc838c9fcb1de43488e2086f70f041bd4e1589aa38527f1c53304c51aae35580a49e1700ec05286ab1e153f36299856687c711541f1476d86de3f34397473b8f321db21bdc05509e20dea34ac6950e763f027f0c5ab0ba51a5e34b872a9fbf12fc1f944ef89b213ba7eec09b0a720eaa7edc01901792eb62028bac9fb33b4c31a4fd780320eaa7eac2191ec53f4e17382e9055a3ef610284ca87c30f847de872e9dcf0324773474f8e9e1c9a736c6810ade07241ea8e6d05213f46340834e9cdb39b438e4fcf9da618da7e6c6c1023d3f2e29883b69f9318840b3832093270cd419789929dab19ec3058ed4971b149c26c8b8c8b5f16bc30681de9f8f078411c4f099e12143a7dfc4fb1f7d1af613c87228d4f1af43534fc584ea07ba7e1c08701453f060438527054d396e29482731cb53efe16d82109f7b1b0408e4fbb8cd2198c2ed86469ea317e47a84fb9871201741ca4f9984a6058c18d44a581fa077c7cc81ee83bb00f418680f903ba1bac37386fd0da6077c25281ee9f6f1d341b94fb588b639da7adc0411eb53e6607a86d29f173b847c4c6a50e2d3a7e74f81ec9deb070c77a43e381fa0f8a7c3c4e1008207ba778c4e100823bc21f1c5b107c53dde7cd876e9d0b051c03a4e058db61cb45e1c4e100820dc23cec7210f392ee633f8290951b0cd45464bb78a7a0a0a5d6ce850ba52e5e2578b91897e17825c6c3731c0e15225c4c0411f152e1e20485a91c0925d617982ff12e92e162d385d09707385c2a44b7f80e61dc4287435586aa2dfc5cb8bb704ce097c5d6826b17712dfe7db8bad16fe13540f78fb7175a2dfc26a86db0e5a0dc45e1435597860d547db8bad16fe13545c182271eee3ed25c1c3551f6e2eb45bf84d5176e2e0c6f082151efa2e125c1cbad16fe13547c343559f6e2edc5e183551efa08545d68b7f09aa3e221aacfb717862edc133825f175a2dfc26a8f9906e21c943988355170e2e0c1368b9107622e245c680890a560f0415343558e5e1b747db8bad16fe089c1aa4fb7975a01045e14fb5975a00cc1b84001861a00027d9c4eb0a1d1cce39982a697970bd45df4b7f96fe2f2a1a2c34506923eb25bfcbc3175a13841a38bb7069208341198b7f042a3e2a5bfc041006a2dfa7d8c4bf04c93ebe34f83729f5b0a24140853304c93eae7c38de09f2b1a8c03a4a8185f20bfc540425f868a0d1c1a4825f1f2a09727d4c10505713e9e2db8fa589ce19142f04fa3883a3a027d0c05100e9399e2db81070846399a7cfc09104c93e7629c809b04c91b3e36785109dcb3b942874e1d9c3a37827cdc497019206aa463c8c705e6) (q (ReplayFast.packedGroup 6 0x1c8c5d04b9d84da3e1a1cdc6bd174107ae3a38069099a19740cf81a90ca62ecc0208bb522222f0c88187250e5e1cc436e86911752138c5f48bd503d62eac39185930f1e1ad4071827517ad07ae25a84b3092e124c02281070056020c1cd8be70126026c5ce8bbd03d608540404bd5892e1254025805d06f22f925d4cbb317861c94348872f0dba01a424b849517aa2ea488e804b00ba0de45f1511d808a020410a8b8897ab19740cf81a90ca61c8c2c9878f0d6a038c13a8bd4976b101488e4bb3976a2eca3a3c41101ba13343a3511d86e61d341efc493092a16a41ef4bb589c62ed23a3c49707b21d1c1b6511b812600aa88bc493092a10142d4911706e94466315846ea22f1d341ef4399892e124c2938398a22b041c01551138d121262888c49717861d1c1ec5103892e440a848c5b10549124624890908d0f1a1c1ac4f699ed2126a887c66507a144366ee8212a21739140f751098bea110a7c0c4df1f01441e2df85bb0ce544162008cbc999b10146664c4f882e1074627510397861d1c1eb510189f608423a3c7470e5143fe2da85b30ce543f60e08337013e05f287dc1c91b870ccc1a940d78246049c06b46578192370a2b0c6570c69155e2ab85608b2b15bc1ea85948907120c24c50f986fe1ed487bc1b907a143162bd875f8d12168a238c41b1bfe1d7c2384ec79b12102c6b4421f9d8e4314112821f18f543d629883aaa1e70a6c01580d700b60a7a1f9c42f07e610a2878c1c906a52e462738b910acd43be1b484c10966159c1da50ed8ae21daa875c4891ff543a616582c30b720ae2873c4ad096e159a75ec3d51d793b1e6a18ec7191543966b18d7f080e3172848c5650c99403e0e08337013e3ac27a1c1b1036e02cc8079091024e3a9a2cec66b0cc2167275cc5170a361842749c5dd091a19326efc1f319c91bc66ef8d4e833719ac33085a082430c9412286810ae20484125819d03423d0a090c6f10dde1c2438b831503363a4a08dc6811d720d3a001c1210006046a871c4e3096e14824e3c329138d05c60b8817518ad29365008b11065e2cba520c9c9149a0cbc5204a21865228825c3c4d7170d334e2708cd29c1706347054dd78a7a375a84dc1c521354166343905885af0be416b4ff5806a3fd2808c61b202140c62fc903085bb141416e45c1827a1702862ccf1042e326a763c21b19c5380e6a28d3b185e322c26c90c51d8e380a862c371178600ec6104c639c0e0db2616d0c50822104c631427184e2379c611826d1859379e13c8de6a0f741ec6fd50e18bfe175286fcef11abd43763328e30841f016c1074c39836a117a3afc75f0e512e262708b888bab137401f841d0ba9309e61c821b184d436e6aa90d9991a086c67250d1a1a242ca86bc2a90c2d28be513894d05fe28ba86acd8b21a730241138c9ca1a31e4485650b19d261e4485850cf95162a52544ca9113b20c9c54450bb802a42ea60cc41707fe30622eac5d506e143360f18282a1970fe466750bfa17e0c2266ac4dd19a92fde1118bf6a1930b2c85782c4a18f0b2c85fc2db0591375626a8dd499a713642698cd29b97135426d84e11b9513fe13490be841f13fc10747b18f62137c2708d68887710ec2314f6584323d92862cd69082a3162705c0470842422a39bce0b180e1cdc5f84e0ba18a382c63d50c5844e086467850c3980e08945f84737844e086c5fb42a78e6e0a9a860c227030142f66b28ef1193542ee01381e5025a0b226e9c5db0bae261a6e7c327217526261798988830300cc0c04dc59ba6373c1fd8dc49ba70fe42088dd2a12f170c84b4bef807a2fba0f6c4db03d9375e26c8e3c9a3f42f46eb8d1f04d2327285fc08903b942f66888d5704da3232540ca8112d142ee0a88ef493eb0be457e4965950225944b8493d927a27d285cc70d0de63b9a545ca8b13ba0c944fd493d85fe24f285bc2451dcd31d663a840518dd42d62ee8426a1671a0414850b18d021652857c10502593bde0df8ef6a15b1a042c950ab8d02164c3c88e9295170cc41938a8aa0af422c2e246558caa0c5281bc0a9206d3f4e18290671fa53ef61829067028640c482b8fbca1530d9c1c750a7816e0ee2852c60b02a611ac22b49f593ea0bc44a450a3816e3e0a592c0b7051127f65928329066a27f2592ca23064e2c92850c8e1125107e60f1828080ab01540fc509f85b6090284ec129032d3a662368e9891c32384471832f122d37ae6f5815891c30ca419a88e0a137071c0df88e2a1330b0c16285d9025915862b084caa12f04441f8507d855241f418f502da05a127a7d5c4e11f55231e84b88c705fe0be44895097924e235c17889149c3f12041da4e1d9c3a01d21adc28306b602440d68e1ea12b041c2135093835e0ba2848c123031d24f64a082f31279423e173822f05d5423633f835096370c9c58d508b820e04b2844c4fd0711421e06883cc9c3f19ac18f8534961f00cc70f498f931e0bcc4d04b03961e2c0a842c4db1f552c362f485eb161904fe09f8e4a8a6b14d41325083883e0fc2840cb45140a0cbc58a42b5827e0ad282aca8320a941b60d7906ca0ff02dc07746718ce219ac332907e811b023c04681baa0ff140c1094e69855239a483ec1b505cd41ee0a1905b05d541e6010812c9dff06b477f5077a0ce2172837c1af20dd37ae6f58f74a0eb04bc1755073875e) (ReplayFast.packedGroup 6 0x1a2417f84f316a5153e34684771c7e01b40068659092e068c0cf8653092a153c2da85b70b062ca4506865b08e6410424d468d88f23fea32dcb571692171c21d89a88b0700342d985b70b6a11040da90708a9f11dc71f806d001a171c32c84970346067c329849502ca073c2a785831132227c40587eb10f20f9421d88968b0700342a7836b02ca06b423b839b0996160c2398f4c88ef1a1423b84988b071784006454f82ca06b42a785830c33117c33084988a9f11dc2a74165893e186424d416182ca0582321c04322351866321858388f61782036cf1f00d913ce2c18fd921190e8e19a86ae80db01b434683a30d820f6430c43c983a20d5a1d1c6c1092a01b434484930d7a2dc43468b390b0600341d184e7179d0e8e24a8493115222ac03686850792199400685e11e46120427983a31ed1160e00685c70cb6067c32985910b051b0635e8493092a2dca35ec3d900d91ac624086ad83a6126a222c44505fe0bcc4c64445933e0be458043c98792111435646af8c6e3b4c84646ad892a124c5b989b7092a124c006844d0bb22d82222c06d001a16dc332866306fe11121e4c00d0b6e01b4332866107420f2234dced306a50f261e583c9079d111622283d08cbb143485e461d87423c72036c499090218740368493092a3c7c5b0461d893e06bc0d88e968c33124c24a8b3905fe26da309c5b50b6e3ff22a0c1670c420c7a036c06d0926125424c8f1f0a82121c5ba443b866a10ea036c06d0be306c424f45838522118e3ce8604887b12d426385e0887711b478b8e9883d713942f0406d801a01b478381eb0b6e0dfc21e41eb8cda0fd41bf903a83530da427381a880db37b4335806d036a0e8421d83cc80db19b43da400d83d6410c03681eb001a2f4424b86630cc22a0c30985f10c32126c0d681af08c2117c73c83e908c6225c2c1461988ea07aa2f8c4731e6a06bc24d43d98cca198c87c406d83d6125c24a806d1e3e2d52036c1eb17a2125c24a85f100da17341ec8499093e11dc0d88ded16ad0f665e8806d0b9a07ac24b84950d0a0f62036ce3f03d601b45e8865d092e068c0cf8653092a184c5a48b2908e6120c24c8ffb16ae26a43448a0d05fe2d4c19a83510e3e42ac364862b02f6044c21746139e3e07aa2f8c1eb0cca410a0b0c1610055160e1d384ca88c7104420683fb17b6116c5ec43c9836e0f24231443d887e10f40dc866d07a107ae249849503d6160c2ea8b748b0738fc24a849303d62ce40368bd10cba067c2a0868916e62dc42e68b61090a286c19a85830c5642aa2c1c49503d6124c5e88b730b9a2d842408bc88a8338fc24a8493167237f450d83350a82184c38c8ee08a83124c24a89b70346067c74c903d16c107ae5e8854106fe160c0f585d58d0a121c24c458397a215041bf84970926160c5ae84838d0a120a2c1c49717a201b42a0837f092626ac2428a0f1c7e2cac32e81a3033e0cd4240903d0d1210bc5ad8b5902260bfc84690ab0e3e18ac79045418a823c8c0d784430cc640f22a0c497092615040d781b1088619b41e88b4b16b611344d54541893e198c3328685088643dc0f544f3892e124c24a81af036239e45a884cd8702160c1e844a7808a422a0f5c497092607ac5a543a38746132a222c1b908890f7e0b38ec087b33c7c5ab41eb892e124c0f5439b8c32187426543998af60f3a1bcc0d107a10d7e00a802702590a8e0089078845713dc2f884ca83d72d6c2e68b5c80db2f44268806d1789076624b849516a906a629884ca834b1d443be408b803604b2006cbc517a2022c00640ff84ce3e1a045c4cd00db125420885ff06da1d3c227400d97a212c40f58bcd09c60e6c392872f04561cc436e800d17262e041cc8041222e2e2c5c7845b075e129c5bd86bd16f9003639387450e4a1cc424b8bcf07320f641eb80e1001a2e541d78bb0801b00340368b88801b1cac3a88495001a10745c4806f08a1003624a87250d22125c1bc80dd0e620e642668035176a1cbc36e86a30962003434d8f6700ea085410c808b0b560f7c3568f8704ce1abc2ea809301222eea045c70b092a1a4424b83790dba38640ec80f506be133432e865b0cb2068c0d2808b1f0e09b42a083150d9a0a8c279870505b1022e24a8691092e0de436e8731073213345da835f1f0e076432e865b034606940d4826d0a82022c366868f01fe1d9a006c0dd001a1a6e0378b88801b1254348849706f207643988399099a00d45da86dd0d460d7c258865d0cb6068c0d28f6700ea085410c87691f0e099c2a086cd0b561a6c00680830d5a1754357cb9b08de2e62356cba7174a2e8c71a8b9e8bab063478a43df8e5e1b745ce42a38b560a8a1cdc4cd0eca2e4c5c080411c8d08ae208872b0ec22f3c1158bc883d72f440f58bcc83f701741c641eb83d612c42668497092a0e6c025805d08220db4392872b0d221cc43a5876106f20e641ef822b17be2f745f0846f03f5129e2108e76873713341cd872508220db21cdc74703f601141cd446f88423ed21cdc51d010107ee0fd8bae8457124c88c41fb83d64444881804117861cbc36e8e190e561d843bb86c10dbe01a4266865d0926068c0cf81a90736038c35886ad0d5e1b9438086ef0c262e7412587230a8e2e245d0841d0baa11bc2e9817d094e16ac08f800305ae002418081fb04551c8e5e1872f0dba)))) (q (q (ReplayFast.packedGroup 6 0x20263cc8f588fab322c7d58d3a8b2f2d5c20883f91b4903f62d880fc8ad31204404836706d6165c2b487d5115d15a626284b3098212ec1b3836b089a15a43f8484588223582419c4d5094920264048447089612043f747eb86ce1faa404c7f70892120445247eb9ed60e3c1c6851f1ce91fa66dc83f91b611f56541866306ce0dac815843e8e1308645fd46fb8386054c0bd46378c1619ec31b46e184463b2a35ccf3f06251a7e22588a48b2f22842b4ca83087e198c81544f1829226421f1c04109c23edc1f143df89c240ba0efc2cf0d1a1be4370805481fb03f418681df0df6394a1e9c69706d9039e0ad831a80eb1a7c03a405589e20152012c6690c8d007e012801f1d9e2252012c01f112a009400b836907a6039c1ef885f01790f7e00f848b11290f4e00f8895090e2df2073c01f090e225200fc01f1012188c1b4848917020eda00fc569003e21141a083691122165c33b83d307be0cbc35c876b0ee61e8c38485851066039c0e087d5016e429c1db853d08ca18e2073c3df112219dc2b483d3003e21141a085970d721dd40a880e68d73124c24b88891e3e21f21efcb9b0ad20dac1b4886907be22240a988910cee165c00f884506820f4c249877501cf039c35c87eb110a04dc3f447eb825e2e4a2b4c36906d618345c543d3803e21141b383690ad215d41e5887c81cf007c422836706d202fc06487d5210e21f200fc0e70fd62e54073801f112a22ac44c888d07a621f425984c106ce0da441985670a8e36cc6da83c11b6d2e6e0df87e89157039c4558b95003e2254404832f066e21a4419824d173302dc140489981ce15f444c4b959d9e039a455c8ab01cd1ade33e80c107aa15bc28686b697270d9c1b5843e81cf38fc0734b8f8a8e3dd21abc36b025210a20e6c1cd06ad217e2b283b48b2f0d9c1b585eb0bd2217c7a8888481cf165c073488185520b122cbc7d50d12165c70d8487112a11d4444860b1db220240a984811102119401480170a7a15741d98833066e027c87e86c50d921d4c3d584570c7604b420484051839165e76c8025002e0da41da83b70aba02f2073c0e700d242a2073c88d01ce19e42ea889481cf0f4c43e888d0ade1f541ea80c106ce2e3c07386b50f1e3fa42cb4b8f838243ac40443d38b0e0f4a5c5c8690c160f7c44443d386ce0da406d83d297033b6405d90ee96fb0da41db435986060d625bdc32f1bd52dd61948f7496e70ae4161452d8a5a14bc3394b71870a2d662fc907a9647158c2ac84ca8b8b19842e24a218a5a14cc74149fba10228844fd8335164528861938a20827b04f40858b59093d2d960888dfa96c3126c24c81b10cca0a72128c25105052d762098eca96b7372c6698cc3099e33025acc66308810d261a48c69082231aa1a4c413082a36c204cc34901a602640dd4b579b3a0fec6d14b5598e610346374b5384c2097429b831e96a30e2425b83aa969713747d14b399fda0b0a1f6c367070a04f422083ed09952c0601d8a8189a613b478448ed91de0bcc4764a1b85120244141499b9c7e266a508c6630cda168a507c03f08323a2a2bdc57b211126de6be84111abd26ae067829e873303441cc49a98a6609fc7f540039ca2000a3cbc797193a09d461d44798bf2405a22dc14b1f41107e23c8e628423107c22d405f8422083402f829c88b716dc22d83f082db030424b871b0e3e1b0c35a81ab029a05b4071499f82a20cbc0be498d88d63ac24b2c26b1f210f0e22d8f7e81cb1c7c3a183d50ade03041e180c107aa1c7c38e86b50f1603942ca809d0a7a0eea455c0cf1d3922a6344855d0b4122660678f830d1239ac1d985a0912f0f5485847eb819e428a3cec4df1f891da658189bc8ecf011488a46338b96150c31947658cf6054c2358ef48ec3030475e474f8392030471c8fee8e8f17cc15682ea8e8b0c9c74a81511e810d6634583588e4f186c83247238bd2406a385d0e71bd11c161bf90868d8301fc83f4357860e0d5a35ec21704322ff2353cbf719c51a3607e90908cb713540f44659a12e3dfc162443b88762a02329c4d319a9186617e90228b0726f417d8b428ac31584223844d137115865b2844b136912be25b84af0a4107661e081d88a9f12ec259852089e712f425a852088f337ec6f7447786921a242be867288d30aac17144458cd60c7a0c7c157031d10ee1a5896487470bbc0f98ce2854f05c460d817318610476353811c83b30a9c5e1411b8cf6151c2b0811a833f05740e78479032505962348f1080db3d0c730400d9c7e01b400685c70cb2125c24981a3033e194c24a816516a22cac0ec848716ba2d6c1d18b4b0912283c21d89aa8747119471f8b2b0b8e121420f8dfb141e11141d141d9892e01b42498e3f165600342e38659033e194c7fd84991356283c344868516b62d645ae82ff066a13ca0b2c00d02ca12cc25a84e709ca11dc2a781ad035e11d424c86190cc6198423081d907d6110c1de8395070e190a23bc4770a9f11d424d447780da125c34681ad128611dc30c8a1108e611345054477892a1a340368497141a0fac23a800d02ca13941c6839500ba139c25a84b309321984230864307790596346806d001a125c24a854f097205940d784771cf2283223bce7903b311dc71f806d001a171c32c84970346067c329849516522d5c4d4833508762d24239849903b2) (q (ReplayFast.packedGroup 6 0x3c7c86688230a7a125c0648f9b078e195c85586351ef6014c26881da8747078c86683b305010e7671f816b20120e74433881f1dc21c7c38a83a309221d6c23a886e87471a24236903d10d90e763448e3f073a14a43f583a308da40f443f43a390420e8c24845299c7e12960df87e68923078467e8cb71cd608644238c0e874705444cf86c50ea63a8423a8886873b1a2424881dd9dc21c643c3867b02a2078c5ba884d1de9001671f800102d6402441e800503c60a0c6a983ad1a990016232800510ca07940f0849b035e0bac3318498800b20a41ab81e11bbd000671f81e503c615a418e831b0ee2181c330814f035a056c00088931052219445a881905de070c00281dd10a211620eec75d0e4242cc72c88b8800b0004414877110ca0c2c1ab81f31c7e224c0f281e103c60e8c0028ce4800307940f1831b02b606b418e86610ee20c2c71f835703c21d943fe883703e61294403839d00020e8c002cc7b19b23384729852b0112077437586e718a61bf436982c1000a33d2000c35703e607842d88001075e1272000c5690616131c0f2802703c2078c6838c7f19ba33dc318862d09b614a46828d090002420c68145b1876233aa1cec1e503c60c6c0ad84a505021ffa002c005073912961ab8e3f03ca078c18d815b0eca1ff43b8883703e615a419a8831110e11ac252828103c216c41d98cee90ab02dc3e845b1861607840f18c8119be342c1d78d071ca61b9c3698f871a01129671f83351062078c5db40018b620004252483790ba0cd440147fd90420cd43fe47659c7e0d5c3b2883703e6215440d476583ca078c18d815b063a181c3b8856910ba20b44308803038611ac3b2485583ca078c18d815b0ad2208441287fd0cf6070c3e547658eca213476b483783c231f40f18cdb061620dc67f885519fa0eb467d8cf91ca639147c3485583ca078c18d81ad063a1984428c465093920de0f08e3f061615a40f281e3063a181c18d815b19b631f45db8831103620dc3ff82ef08d6070c3b2869f1daa00e426f910b1cb51dc60f281e103c60c7418d86690ee1213e0f18d1e909b14f404e82869097201404f87cc908f007400a8080908710f485d484184322ffa41fc0bd0c790c4642e847911050b4e18882d105a63762415c67b21f51e4685687911fa1205e194882e901f054c77a48019062224c19688668ff712246f147f787aa21e23fac4750755007e0e4801e8fdb0ca4878435786ae0a6c0f081e305321f8e0d88f6c8a9f30d41358c9486af1f8c1ab882b03c618f42a78d1e8c7b078c7a3454f86ae12d401184c3002a153c2b38623091618f405e47e386ae20ac71f8843064a0ccc420861710b1153e2a78ed91001153e1ab8023002a05ac05e83b31cd50d5e0f1854f06ad1f2e0f18283050214f404e898c8923119424c435786ae1f2c3f1849110011f8e3e5861710820d5c71f884310a21a040f281c302a20c9c16482c502260bb41a8871f0d921fb23e5c8591c7e210c3e58801066a070c1ab81e50fc6409c38f86c90592044c3fa88410ad2213c23586fa8feb38fc4218335038605443f6c1770fd702740fc47e386ae07943f147cb86ae07943e587e385da0b123e5c7cb10b11f5e05d81f88f971fbc420860d1c7e210c194835710a21a040f287eb059204a43f1884b038e1e3438c87870c72119c42787ad81763bea1abce3f10861fb442c8357066a0ca440087ef10810d5e42887ed10b2171c71f88430d02078c1ab88010fde21043f5860d0c6a1eb439087d70f1a07243e580b305011f5e0f282ed0fae0b0a1abc7ed10b2171c71f884306ae213c3fa87f086af21443f6835710b11fd63d687211dc10d5e2b488410c1a38fc42181c30d020cec78f884710aa125c2b78357107e17ac179876b0e2e409a1abce3f10860cec0f281e108f221342f4876b0e2e0d5c3f147f188d618da3f7c1e503c6039a3f6c1e30aca0a0a3f5c1e30a7a02ec14347dd83ca34ba3ebc12908791f0e0f18b988ca319e45c7456982ce15a231ececf10b1185e0f281e30c2d18ee31e86510c7501b600b806c8d7b13ec1198e6e8a6f0c7c18d85371fcd1a9e1fe8c9689a713842698c9a8d3f19ec7e7834e87ef103420583f71b8d0a9e1538c368ad307940f186210645153e2ae8282898b1af4353437d86fa3b1434e44c18676054c7c54075806a01d2202cd891afe10146b144bb835a198424e44b385fe0dae0e390b286d3343c645826d1a890d9e6878c8b04d630ba1abc2ff2051046605f86a4805315d47bb401786ce0dac2b48017150610fc33181af0939007e2b78896802f15a426284b3098212ec2a787f1002e0d5c457844d1141005e2b4854f1c9e007c26084bb096613143f8836906d6203c00b83f5084e10a445785dd05820afc17f88b1066a364c6ca8d8f1b32328c1f18d96802f153c40784c1097612cc26287f10ad200a400b836b114204b408c8ddb18de0fdc636454f90d215a41b5854f0d3e1fdc22390b50fdd1a7e2b4836b216a1a7a2a7c5691c9e007c1b383690f86112c0e3869f117a205c3f5854f0cf60cd445b87d706a640f40728665079622723e1c5691c9e007c1b383690fee1fec3ee84470cfe070c19a87ef0fd6153c3fa87c306a640f4072866507961fb2434c56906ae1a7c3f784470fed1a7e224869e8a9f0d9c1c6838f00fe153a42fc3350ec9) (ReplayFast.packedGroup 6 0x1c3c386870710261c54379871708b23b9c00283970732202a08fc88710de19ec1228deb1b9e09e4642411982a602cc014800103c619ec0e18ef51bce3b5202ac0c300aa039e4278000818702cc31e8000816700a400082671c7e07940f18333066e20040738806805300a43ec87f91176113435888a6805300041ab8e3f1126078c0148f4510e900a671f889303920d5c05f80dd0002099c1a081e5004607840f180150ad20c6c3b8815b116a053c43280bd1032124c198809f185230fc16782d11f120d32002c67b21e23b843e240019c7e07940f18005005220f40008247066a0c6c0ad87fe800302cc014883d000a000426384b5098612f43f08305105a32343ee883b05da19ec3df821506ae075c0f081c70f1a1c6c38e87990f16030c37f823b03ee14247ac851f0b56137c41c81e90ae242b4369853f0d99030e03482ed038e1e3438f86b50e361b0c64687dd10761efc10a835703ca075c41681350dfe05340fa844d022603e47b9803d05921b4c36d807f0b8e03d434786bf0f9216bc061811f01c605c434f40b380521f7c41e800503ca20ec17f8d3905860b1419a843d02521ffa014c02903c60a0c0fc8e3f0fae402402ac3b303b900a6000800500523f1c0f08237042a1f7469c8c8d19ca35241678f870da61b7c02a838b1a9500a617681e3050607e471f8357068207941828119033e19ec19a80b30fae40243ed8815100615a418e831b026a17ac1d888110c0e19ac0a781b7092600a41e7880a833f21943fc88bb038e04d433f85eb033e113424288a6833f38fc1ab834103ca078c8048569063a0c6c1d888b50c0e19ac0a781b7092600a41e7889e8233067c43287f91176071c09a908d0e2e113445387d7103240f40f181f906ae0d040f28661063a21d405b81510fb22f0408c419f83c60a0c29e81f90cf6068c059878d0e32067c3c3863503b218e20cfc1e503c6181c305860d063a20140de819f10dd076623281f9034602cc3c687170e0e0d5c1a081e50b8e189c16481d9092607740de81550fae0c543ed8815100604d437f828d0d4907760f281e303b70c7425d831a816707240e387c101661f6a0ecc1a303b21f5c40a41d98b8e11943eb87db10862044225901f101906f640287e510e604a4226886c834719ec0f182830a7a07e404e8357068207940e190290f961c7c38b87190d921e1c0de86350b8e0b2408981770346053c0a8831b10b621cc2ae85eb21da21c20dec09d03ca078c303860d063a21bc05b855d1e3e1f34438876110d5014e0f2817f03b618ea002c0011c7e224c418800500a6219c2b487ef110e201c3f3888f037e19dc3e540539c7e224c0298677111d014e71f889300a6221c3eb8807094a1f2a029c05303ca078471f885d08f20c1483b82e305860b1433481b5087a399c212845e80a738fc449860d03c60a0c29e81e5111e19dc0298fc7058a14242e386350f5220243f340539c7e07e417687e700a607140df87d10166201a029ce3f03f2215409a84531c7e224c1ab80bf00a61f5c1ab8341100e05440d5800d17a5014e2f586770c1a078c141853d03f20d5c0f281d70e061c3c3d582d90c6a07dc2e385cd0b960b2443f8129100e0ec41888d4c800b38fc41881f91c7e215471f889300a6078c14181f903ca15a418e831b0fde0ec4443866b036e201c2ae83b308d60f3c44587f71aed000671f801d03c600540008005037a2084418886703f2076480480b303ba07cc1868c83043202045fc41f383ca007400a8c8901021c220eec1e503c2078c66c830d19c1076671f81d9104106f60f987c3037a000471f84c7096a130c0f084bd107a20bc123867b19ca2f046468217069e1c7c38b81dd038e1f820f9c1bd000a000471f828f107a20bc3e482470cf607248788bc103e50a3e71f81f903b202ec80441d983c607846728c8d1a22436c10c852b01122ffc1c58d4f1a9207646a541bd80020d5c1a081e503c2078c414881b103e06f433d87c30f8e33945e08d111a5e02fc0e487ed051e0c3c38f871703563dec09782d50bc60bac40e431186c6183418981590c6a16ac29586991f25091e40b8830800b00040028e3f00a6078c0fc828307623532002c005000238fc418883d0ffe20bc19481e1103612d425e8ed90a42436a0f9c71f0e2e07761ab834103ca07840f18ce51a2234bc0f9828f051a0c3c4168f7b0356178c83a41bd90520ca440f40538fae4022002c0051c7e00040b5900900a620c441781c31dc2054438f87170e0e06f40ac41db82263d7a0dec81b03c233941ab834103ca07840f9828d105a11e441a87df092a3cba029c0051c7e00040b5900906ae0e741d18053219a14f46a981bd10ce21c40e185712156143443941bd82a214f41ab81e503c211b423581db1116221c43f86791e3e21e406482470f121bbc0de8e27062106f61ab80c90cf215c41a081dd037a3c8a123c3570ae2164c286888e83bb125c39f8f7b0d4a10dc1e341db88d611b40a8853d06ae070c770871f0e2e1c74383878b02b2091c14781dd03b63c7c459424783c231f47788cf883bb1d0c33d835703ca07840f9828f051a076c431889b08f2125c7cd83c7115a10dc7bd41db8cf6078486c859280a70d5c3de8821103e209c33d81c31dc218340a885710e8a077438f87170e32091c23587430dde1c1c3c388250626))) (q (ReplayFast.packedGroup 6 0x12b425c85e080a3089c028445d875611741de452b86020bec50343c1870e00aa1bdc2cf06110226295808907821ccc1bd432d981209dc5ff432586560c944fb832d1411200669c8c8b04ee35123ffcc8d1aaa089c5ff47fd85520baa192c325066627fa3fcc51312950cae198833706562c62323c6830c8d1fde64582691a1d09be64a82691a2d00567a3801504ea09bc64147f1991a3b246a447ef9a7230bc13a8c8a8f2f1e5c6468c3104f2355a3f6c03f18951fae3df82e68fcf11d4759453b8a7607722e0d00307da17023f2c4dd09c2375c66b42b7856e00aa3f0cb651c011f7e27c91088f8b38943e2442d9f1a10b2310c62120411f761d283ce837b19840de47db9dfe37723ebc23b1f2e0e4212fc25f03621f5a3ecc30504811f5e82884b722191f463df86728f1b00643c64003807e000a3e6cc251d9631223e5c419083a33423e4c4190dbd1f1e36f841d1ba114be29787c58c3607723c6c00f0f19141e77685f503b9113e1c28506834b113c0d283a28f872ccc4d882f116111f062098415081e37223dfc5f70be607723dec53303b91eee19b89a48f733b3c83547b788d20ee23d5ca0506562c523d4cabb05e2260a3d0c0910a6e0972047c08f01791e760f883550b7a0b8429681dc8f1b006c18947898f120ccc1988a188f132cdc19b8a028ee3270c198833313a5101e2038eca8edb0adc0ee47698c8243fa16dc2db1f2d1d9e02784ed16fd0ace082802a84b70acc12d802a82c3058422f4765992a30d413a8d4e8ec3198c33685a0801700dc35f86a900151d6e581898f0ed11d3e59682f1160d0d9e1338f3b06cd1d167a98d44887f050421f473f815200aa31ac5770c691c3e28989b8862b0c54230470d8a4e0d8c26b85a91c26384208ec037023a3f0a384c49b093206bc7b747039f92425a37fc22b20a9095e51f85330771058e12b81631dbe0a72361c46d0d851bf61138eca8de7016403b80570f411bb62708e808dd7107476546df8dbe1bac63b841718d91bae1ff840118e51b7e63a8c7881b7036c3dd46cd812e06ea09fc305027d14d614b85348d8b136c0f442298452430a361c67720a51a963278efc8d3f078431f86410aaa140c0ee45bb897216ec175908f1d551a662348e9a8ca700ec3db465180b608cc75444bb8b5212ea321c99b136a0ca44ca463d871e13e4290463b8962148231ac5530b4118c613c8faa8c4f0fe47bc461184623efa307c14907c300fc1f045e38c021eda2e9c4f90711172e7ef83aa8b6300fc3b645af80723e022bfc2eb1dd20c222b4c4df1fc1155e092802a8a9f09dc0f486d90dae1ddc3c185398ba612a46de45298a320772045c00f0115145619d80c1105607247c44513932624fc19489408997154c2ad81dc898f00443dc44c580863c02261c2dd1e5512f601f836e897713840208bac896b137420b862b0d2e0dd2250c7a50941129607386a489433f046fa8e10892b1204217443788d610da122c2452172161222cc47f02ba1162032c4e30acd01860328060892311ac807416782ce1884834419182ae0642234c09b0a72098222cc1cb1c11036606c802a887b0e6c12a8fbb03b910de0a98e0f1e6640a2212c473093a06bc79a43e3815203b21d1c5150942144a1cec0311d09005e00b8b228737005c2ab4399802e3ca21a7c0170ecd0d3600b8642862b005c1cd422b802e08aa0b0c01702c1063e00b818e8627005c8794157802e055a06bc01701ad0c4600b8ec285ab005c75c42d1802e374a167c017206d0ad600b8fd2851f005c7de413f802e04fa146c0170afd09f600b8ff8849f005c1274271802e3a9a136c0171ee1091e00b8e4a843b005c72e41f9802e3c0a057c017015d07de00b898683eb005c30841f3802e37ca0a0c017028100ae00b802a83bb005c26541d99a3a086c66c41d7891e0ef20dec66b0b45068e33d87ec833f0cd43f8417187fe0f8a0adc3d50e9d055601d836e829b01a47ae40b3898e02ca09dc0390f3904a6270865282431a2c70d411f839242ca08cc13b08d1039e0068bc681a30d2c49e40c3837e3a62059c5f3056901567148e3680a7131463d8c8b043a2fc2014c54f1a2d000e2098002804703441e74015985609a460f40018baa0002002ce330525000601180150002099c0598053107e014c002846500aa00a400083571cd6074c0618245100a11b4791886c818712d4261800104ce159c0298055016600a471f81e31a4e151c43888131116056479f8ee080a7000413384b50986039c76c8566800b001405984891aa5001602a80b300020d5c0f180051dde2012002c00500aa02cc01480011c7e0d5c0298867048a05442c2870f0e1a1c1c36486f30f4643f432887d1111639fc773887880a7001402a80b3005200041ab8ee10e3e1c5c38c86c90dde1c1c37685850232014c139826d02fe32dc23d886d082632ba029c00106ae00a477087170dde1c6437687070b0a04643c3871f0d92030c0598029000232dc13580528233001402a80b30002099c1ab84b50986078c6928ee710d60464693827d0ace39fc425411980aa00a400082670046078c00a854704e221c405e83af0731001602a80b30052000471f835703c6001408f8e3f000200a40598055000a0d5c0f1811910ce091469280c381860ecc073400586ae201c40888050c16091430781550242) (q (ReplayFast.packedGroup 6 0x194c64745af9f2230cc2d78d688d4f1a9c62546ab9f22104c625437193f228641948a02854f12c42b341d9854e3592042c4d303b20dc460f8c8318961cbc042816f0d5521960e88f1a90c3327c6908c3d12ca35a2146c28d07a11c4e10e829e86733e441b88c1f18961cbc0b78713067120364068851986600dc62c480d9f22203240dcc951f22357a406c03b183d06e671f81b88fe30bfc53644f585520c7c33487fc89c332345c48d4886cf32347c88d48858f1fd47c88d5b1aba339c6af80891a250a9e673821b191d085e6b28f91193506e60dc82f5054e1fc20dcc01109c237a427d84f7095e138c27a82a705d20b940d781b920de0aa414f84c7058e09941b38de909f613e425c85d51e46126c3858fa5075a099c61687f510c23e4410b436786ce1e32270c2a709c20bd440644e18de61382188c7bf0621138615384e105ea1fc63f7878d9a763e4464544e180020e342ea805d0102011427082cb09ce17847918481207a06bc1db86630352141417442eb85ca17cc2f042a780220c241538de909ee13ec175807700f6074c07842eb86120a9c0088de909ee0b1c87184e3098e13ec3e484f9097201a42ea870b0f1a0af42f082eb035e3c8a3c6c26721d6175424a82c910360aa441e8fad13f621443218b1f1e92426c225892b0d6e2d22153c309054e1bce0e98f83093e015c06786630de5130e6fd909709851bce03d838d05ba03c2153d0eb0baa131c000830900220e3402e8081008a197427382bd0de62e442f08f8f04ce12e46fd83890f1a193c1d682a70fe221566ed90e51067103c62c47f1a17a272c50b850d14291e362f984b91d563eb43c682ea8de73c8c240903d0bb206bc1db86630fe206a232ed0eb0baa30b424a90c705921ec437982a90f122c7c4fd865d10a120a60098e708fe3141417547b985ba141402a46f3a1b61fc2163ce7b0d3d083e6478d3110663582008c011041d07660ec8f90841f062c2c4820f1c7e0c241634011841e062c008855b00021d7c0fb886b0e8d1a7e263804501020c4415d901c841f062c107875e84b7078c12d461b80321bca2afc55f0d3d145624b85148983070c260418f8002063a12fc29504bd16ee7b587b8897b170c2dd43e3883212f21ccc0cb07c50a6e14d8398851f17e4147426d800209b20b1c61b10a9034e069816289970004265482180fa01e4408c0010055201600081dc8a0707c4281416d838a05b2260c4930981046e199811a8f932dc479546338cfa18ca123d067048d1ede2d880f9191109ae32782dc83b320145c48c2704d60762163c2f51021062e0c5851700221664271859b0002132c31a8e3f1ed6000418483470f7e0ab487f901d01020114164418b9ed6145c00885990b36000472c8dfd0366132c81e90ff0b7a39cc163418583160614262478d836a1c9a270c2ad058511de180892688bb20bc54b425790522a4a008c7c91ed60044021808100323b6479b40118b3e1f243cb80110336194471f859f0a3600042c480db04ae21941844257991630bc6a28d3b09c2343a0cdc761033611da06dc821145d00463e487b70b3e1f241c5851b0a2e066c7b5857d01b61e34040801104ae12fc13182b108ba0c7a12bc00104ad13862708bc31c0e3832435c1af1cb11db60af876c8f831f045aa486990d631941fe8d9c84af095c0ee48679f1a095482d47f59922324c63d8c950112320a10bcce7042e323a3e4c59f0a3600043e487f50ec615dc0fb8ee905120a0c0d687271f3d1fd643382671ed6162418482f50fea1a246fe9113075e40f4739886890d70fe42098c6690d334ec6a28c8b1a7e3154020841317191fd61428689222637dc2d085770772026c3fa48678b3e1f24328851b000221963448e590b4206bc3a381f68fd73e741dc47c99ed615f43c6808100860a2222ec45d07710b8e3f581e105c5100e20187c91b8d218e17f89c890c3297452282ff12ad169610485a490bb0bf417d89828d5f19dc3574311a0ce0c4242dd10708811db6000876d0641216608681ba90ab0ac418e47859f861e14708485190a2290419a8327148521464e989c713911db612a876d063d10b621682c8909f3e743938a3e909b050422047c7812e09921f6c02707d919ce6e887c7147a1b7a283c5070ce51f6e0f8835500b61f6a425cca11992331c64380fd1969211e1a3859b0aa6132c3df85bd05d52106646884119c9210e28d81dc81e341bc07882eb01960794155802a907f0b741c7483d991a3bc46a4483b8a0a0e3241cc82512d120de6458ef11a7520d60e1829090630cbc542482f93be0cd4559482d864e2a32414c9db066a2aa2413c123024e00aa412c973066a24e2411cbf31f2230322a4c4d918c61522410c821152e0bec4b8482185fa0c044b4450386aa140a261c4c308f1207e10c8ce4903b34446a78ce51a9602246a6481b85920fbc6c1481989ce178240bc34703e600ac0dd810d05d520561848b72902733bc6bb8d1b1ae602246b6422984523afa2fad0ff0bc1113e2fa844e87a704a41e9420f8afa083a408cc2f1a8634ec10f8b0119c520366458d3b1712087c6f7838c9017325467682171a81202671d8c00900f343c6a08ce31a7e022469e48059866323c1358d12900724dc4b0895310be256a3b3c6e3021610aa028c4d500660142399c1f3061108861108766895b) (ReplayFast.packedGroup 6 0x7721f0c8c111ee0bfc47743c99d962fc202fc4fb00bd0eae7c682c286f7019c1c74371829605245f64071806a01c21b4c55503b90d1e62a8d3b1a8e2d2c696433980de071435b43138dc64172188c3330f2109ae1358e6284c7098c6f442cf8a8e19e424842c788f61872155c3e10e5e00247ca42a7874a0a36095855684c713e41c7421f819e414202bc057162e0cbc5a3421b897e0a9a105c4810779062e0c58371166e0cbc58941b382ba27f40c58447089a1c3a0c5c371066a0c9c59041719256233c225892e82d3135410d84ed1dc905760ae8169088e112c4cd41699346112459a415d967a26742268b30821711344ac408982163e446d38da919f20224691410b9962321463e80891965042652689fd02121fe42258a0c82130cd458d40eb998a0fec65e40af88220fec6d640a78f1202165528a91066a276203bcb63136201662258b6a80af27f450340118022008e0d98667093d004600081090022008c02b80eb01d21b8c03b40578046004433980af1ce5008e0088109016e0164085802309ca062c31d80570baa178202bc1ad00461394008818b0a4213dc021808100b6015c31d871307160a3408480a7095e1bfc414826707ea38fc81e84810cc20fcc23083b10506057404282a9057a0bd441b410b8046062c31d84e51e46042a02cc01100b203ac0b8818702d106162b28e9282e301640b88011008603ac040805b1052008c0c5863b0212029c1c58185185a06c413386191c7e17541d5820b079a0f441d782178cca1262105c1cf1c7e06bc0d6883d09ea2c7c4fd8643089624ac1ea8b48830b10fc1f884750e11016600881090416016437180770ce605a60b88e72814f029c26340598022042405b8011093e198c24d8e3f0086131c41480811e02061402c805b08ea05a43fe83aa82e3004479180eb092a02be00880430102016c08482671c7e40f4331869f05ea0c243c6407780ee02ba084c01104220424075826282bb139402d8815203a0af418841098046062c108863b02ba0424272810b9d0e1782084c0110086008c1c5818b09e60aac0548211041601dc015810b0212087c25782c71fce0b3c10b83b1076605c210bce3f042d0b3e40b86631c610b1e008821104160aac10f90dd053d0aae008821104c7131c79b81851ff5087e00880230316084410584f3095e010c02d86bd0ca2020416780a9037600ac0af826321ba3a0a10bc30905ea1f2c1b48836841706dc07484c482bb00440ae80e900ee082c011818b09e618ec257838b008602a401586e302161d9c21484e5075e0ecc3898fe71a3e0b1a0aec0230022062c27984af0086131c41480811e6e123c0ae821186860d1c18486de82bb0e2c021861b1be210bc0ae84e50dfe0fca105c0230022062c27980431efa016c73e86510102139406787670e7d08262258a5c814b3de464540238416029403b802304120f2417a8001002203ac0748bbf0dc6010c39f42098046004405280e901d601dc021800104160c241a182088417008c0008011014a03a4075807700860d1c104c6e30e7d008e71f80228213042442c4023814a004405b80a500ee00447b580430fce008c00082c304120bd46a18d411a72082c6a280a90b2200ac1578a8b0f56433a105cd391a760b0c02182cb1916139c5c485bb0f1a087c3fb820b01223f8c157831284130b0c000801100860aac39f4023814a01dc00880e901d63dac0218309068e0004054837b005606ec085815f004637ec10490051a3e0842104c0a500ee0c241a3801101d603a402180011ed602a4015810b1bf60dec01181bb02be084468f8f8504123be41d786a51f71084610b82111036164443c402380860004054802b055603a41a380eb0376057c08583b3076226a416484e70b76008c14e833908f23b741c481708673139c7b583391d56159c25c855e8fcf02d400846df868e2f2a339c0430306061c780441b9d96322a134cecd1abd02960088043014905c6163881d10261fd41348d131a2a34640b88d0c880719cc36f841b08051f462768ce88de732347bc8d488d57357c4db8ef08cbb34ec2098c54850b0eb423d8fdd050900ee428803f0076306a30ccd5f192a35f48128c5a8b071754385420f841e31621d5c30905950ce625b8a211d550c5e1a387d0861734ec64587cb1de1083e1fe8d6083f70c5c0eccfb1057103c6078895d0fe22922078c6190b0500460788011033106e66a28d410b22350a078c1b9051206e40088e030f2e036a052c1fb010102161858f9c802306e41448010801705bc00540119c7e004203dc4af075500461078309002201dc03d86f303a638c4328866301e100460dc879706ce0044042863b0baa0ef487584811ce607ac61682c905522a22042c38d00ba0b741dc90eb010211a40168045010a30cc62c81d901490c2e2a08fdc842332747c88d66841f083c0678f82841f20a426381b90612004487583bd090239cc10784af07163d243f3420f8f2e20341de848108ea0ee487585d506ce2d6c439838d0cba017415e82111bf62d44792830b041e0ce4355882f145614345504879955e21d64b7844b154d21ce7aa821690e31f9c1de463b897218ea437c1b7053921b64a8832912c11f2e7248d468f831f047c88c4f0f963142435c1e302223e34129802a8ca73b1c208840d1ac516be2d78c1f193e))))) (q (q (q (ReplayFast.packedGroup 6 0x30b43fe85ae820719ac33682bb20ad002e115807f0015035e151908b1099017601580d50fb900ee6b48ef1193d002e1158011060e08542b2826700ba0af4160800b04fe00ec1fa83b3017602b41b3864f08521eac410810f02e603dc18d85b100ae27ec6b28c8f0a1637e203bcc8f1aba316427f8d30807709fc27382670bc23e3c05d8163041e1fda005c4e7042a099c01d836700ee0fd43e5864f02de002c36d81e70f6e323a03bc21504ce17842568f8f0b6a083c875818b1f321db4410405d84560044183821500ba1594133807704fe0ecc05d80ad10421fa406b82c90f820abc3fb40d78fd20c1c10a800105760d3c08183f706361fda03bc22b00220c1c182822f0aca01dc2ac807d042a01741338281059221ac06b8d830856056c3e387f682b710ac6c18267053e3cb43fb40d784a60abc41040778456004403e8307045e085402e856500d20bb415d82810a66035c3e385630502000413387df06ce01dc146809b09020eda03bc2810a66090c0008377054604b48458fad02be0c7c334852f07da0e040ae829b00ee1c3c40a815b1c9a1d9a14dc3fb108906ce6b28fab1935035e14085330002099c14f829b049a035c0d881250ac6127c33183ed03660d9a03fc07f0021193e6258ef118b1131e5bc83d516bd098e24480bb039e0a043fd826d032908ae875907f072a159411582630a32085415e800104ce38fc00b85b70b6a0b042ec84c704fe0ecc18e88550fed131e40d83670c9e083e3538fab041d10066348147181908ae0008565072a138c1338263042a08c428c86ab04fe38fc2ac83b3015a02e41d880170932126c11586610cca06b40d88321079e1004263810989da27ec02b810908960f5433746ab9c7e1aaa37fce4118011aae1ca82630a3208c427182810d560edc24c849b0cca06b40d8829f109d1aae1ca856504c608c410a826709021bfc20084c70c9f1f2c406870e803f19d475d864f03161aac00f88e516f6246237fc267042a1ec42638e230fe210446198c8f0dfe339a40bcc9f19ea0864605481589e62512409c44711a108ae11585c0880332345ff881f08011fa684a842e80ab0e3c2e08054815f02bc3f4480d81c230047bc8bf08ffb1fc42ff8c5f193640946b247f9839e122479847c7839e12240ca44019a92356420886f2832b065473287c6852f3e443fa419784fe0a5c0cb43ff87fe3eac6b08d690802358a3fbc18b0de5093e01a803f17d5065e12781968feb323c6b2822718011fc664f8f911ad1093e0918127049d1fbe0c5883c873718fc32085d707351f9e7d58d5a8fbf327c7d58d688f97307c7bc8c328f7707f411d47af992a35e41138c028f5732647d58d628f3b32646c2822718091e466728bff1ec635220edc42f0576076a3b3c33515c103662b8876e81ab035406c473f9b823de4665439b8a060e6a283c50708811c4e13183948e1f247c498833511c9173e26f85cf03dd1c0e4d189c1066a252237fc0e11ec91bf68008de88c9313b4226805683eb07d432446e38252137c26a8dcc803f2cdc5b68b4f003e24c236fccb51de236aa366ccbb1f5636c21ffc6cd07fe1b7a202cc2301c232d21fbc3f708091b7e8828cc48d9b33446668cbe8cdf238449a45bf9832304c2008c16882f3f2484b831d063616fc81943ff882e0ffc66744f389e6285a07ecd291b2236ec07e8dbe8a0f19a4336866f0a0d1b163818f8c8d7b0bf44a446b7953a2a3c1948a86847f08fc06d46319a8a34ec6458631185d1aae6188d4f01c22ffa352c23701b5025604a86cc8947128c70b86c48ccf004c80a42f585ea0e522bdc57b0cce25022bdc3310f7511de2bd875e85eb147c17a855d01b50f8623b83e085eb3ad417a469f96160bc459a467385f20bfc57f46678666252a321cc03192a35e437e8d5e8c3b357c5c48c948c371cac3bb8b868c2b23bc46d833511f1034606889f112820be450345f591fa240417f88c28b872a8c4b641d78176075a2ddcd9b171232922d2cd9f171232a22c1cca31712364a17ac2f50b3d157e344903c868f21b44a942f581b61ebc1a381991cb206bc3b082f5107e0ba2052c0a51a750d1e28d86890932120406d88a90ec218d46fb8ed9000207dc1c78347054621c4023905d0b82006c2e9434781b622a43d7883f000207dc34484990902127c0d78761068e1104434805304110d1e2db85c3068d155e3ef81dd0456216a290c4db170607ba104ca570412255a289d0ff03d511de28982fb08ed144e46582fd11ad13de1628fa90595012605c8048850b0ee414283bc89eb15f414d44ed8a261fe44d28327132d015e4fe805681b713b40cc80db09da1e32264ca3f1dd613221b8c3711cad0d1e72b834689e7112c50944ed89da0e540e98f6b095e03cc721858320a2347a276d0eb0baa0e5427681990dbe000438584e30b36166424f849903620ecc27980150fde12042a982f5054617d413082c50c2a16943ce44f389da1c2c2cd8499033213cc616848109e913ce276870b0b3612642cc84e303321b7c24085f489db0e542768d1f1e321e5a276c19909da13cc61684f58f122ffc69c8d590c022c12279c4e5167113b6276849509ca18f2276c2cb09ca1a2400085d903ee1682263cc951f56357a262c6ab1929124647688f688f3325460182231a8110fe058873e87e716441d143f1a002) (ReplayFast.packedGroup 6 0x10c413f82650bfe0692094c01f00be01941178235071a0e141fa8589042a000413f82b3025209942ff83a30efa132c3bb8b8485670fd42ec81db89ce0af416081a903ba076c087852300ee3b2c01f8a8118f50a6601083e710990896648822518f509fe64d8ecb1ac909966b48ecb193d08967f28fb2803f017c13282250d0a1264322801e844b0154132822504d72e4402e426580ca099402f8079046a11da112c4830449099602f8065046a0e32112c05f00ca01e411a805500020e3423b821b21ce40f4791838900ba19940d881a9079d085e2878fb30fa106560fe8f2680cb019410b805f0bae18fc32084e70002155413181dd0a0608ea032c19500be0c1c10a80550002086c873821709ce0af440c81a91f9a159c8358739090a3c8c0d883cf00c9085e0ca801500bd08261df83d6832b3b4402f40779a9201dc689406380c6358a0bac3c91801018e7658c9880bf00443898011072a16642cd851709c600040ba805f0aa61f2418483431dd206bc2ab405f89c607c4031805f06aa155a0bac3950b32166c28b84e3032a38fc184902b02e906561ca85990b36145c2718055000207c41aa805f03ba441c1c7841f1bde0b7413587b9062e3c9418c84c880bf07c41aa85330a5a0b7c02f410b9fe22502080c41318b503f64c489988133042c10440899af232541128d4080ab159402a40578a06084a02ac00b00ae0004185808901fa005c2dc82c30b6616dc2ac82b309ce02641d9827f017202ec056905d1c5204042208fb900aa126c11981b10531026671f80570002002c185808901fa005c2da85b90f260b0c1598267013204261c8836681fb146410082388113002c02b800105a6005c2dc82c30b6a16cc2db855906360c2c10a82b30aba139c1338321032a0a8c04583451f5a09941d980b9076203f40598213046e0e2c4268217021202221a2c76d20fa208410982368643002c02b800105a6005c2dc82c30ab20c2c1598241047201e403e8213016602b415187c705010b4e005830b0002156425c82d28637002c0cc430b8566015c2ae830b095a37a2185c01107290ace0058057000217642ac801705660b4e131883b04710ace02b855d09ce00b2005c55d00150ab61128c8c80af157402b42a78ba60e3a103cb39059502662448123024e37940e78613076e081c04c90f481fb212c3628f9101f909d6371874e811f18b404741fb83c20e6a04bc09703f509be33d8dc284bf06dc12f423d80fe41fa0f1c1e50565076e0f187bc832f0cf416941758002211a095c5c707a5040e25885c081a3104c307409b882613c2047c4d70a9d021630b843c80bb0054008871280af158c00a802d802214d200ac01f002a00b402b866700ba417416582c9207e1a9c24c85d509361984332821b035a06c415c829f1e7a0c8202ec057005a005400f8e3f085e04ac0478f191fb6199c10a800109321754330866506420174032c61d09c20c9418d402d802a007c2ac8563001602ec05c80ad05960b148648105084e20841c0905a802b38fc016801f076e14c410a800100ae12642ea849b0cca01940d8839500f201f404286a7060a0a7c234826f09c20ab400a81db06360a9c217408580020b2c864828d013600540814057803e3fea016c01f076e14c410a800104ce15942b1800b0502026c16582c5010a0414410839507020e3c11b823d04c6416c0338f970b4e0ac40158197005a38fc1fb81750316015c06886010d99098e2718528840f161c0adc16f00b9040e329810313be1f7c300830a810b109c82d8519047208140958206803f38fc1d98215003e43ac2408475090e086c042827509c21e246168e7705350216042815b1cee30b200fc3b3075a119429e800104ce15942ac856300160a04165824321d6120423a90c9068a098c32c8045071e08dc7cb815b003d0e46324818a870314641c8850504750c6e1c084fc810b021437942ad89c20edc2348015063621843d5862f07fe2a920cac1cf091202ec0ca4263858a158c2ac82ad047a098c03e90c8870327ec1ea86b681a3160c33785a5031613f431785bf01c212ea02bc05710461b342c180d1118e10141c08f8108da173a371c2ff13e91b7e3d48ad282df0e0c0b7423d847a0ab400b426f9036353c3b28f3d04dd16ee6e08b89199505d63e686df0b761cfc0ba80d08d8b36ac5c48cb48207040c37981750f951aae20890ca8d4f08c4117839484eb327c6ac8275187919be6568fab1b4518f600882288b5f08a473e80528a6b18f41ca452f849a105a285c52f064112ee6108c45188212ec62142b58f7e0ad2069c2b901a6084a27fc2fd05ee244a1a2c2c50596041486482a320ba01141a28281046e090428c81dd056214d42de423d8a32081411e410b82162994224895e8217111c08544fda142238448d832711cd13464df8947066a26821c0cc4701c2303a18dd08b0d8a0b22129c3271429085e10b83ca84570f6c21b420790d6081c82d4195832a0a02005c22b0016083e11a801082531b8c0948cc509a23302005c00b071905be06a83d082b70a6c3f8410f98962e2462c410399323de46b1400b8002002c27e8017020617640008017045600442b282670b6e0854332830705820d9c10790eb093e062c0d687268207002c27e8001002e199481e8267045600442d3807d0cca43ac24c83b30206)) (q (ReplayFast.packedGroup 6 0x328c3138d9680ef17ec03b4225864a0c34416822485b3326c13b8d8a856719a43e2425f85420b5a12ec2ff2119096e38d87170e021c1c32a82d88443175c2ed81dc843f015475a413987921cda07dcf971bf6398a04ac023012900de77087190f0e1c7c38a86c90e2e19ec0e1833b09263b5430586fb1d4642940cf87a5006e0d8c0438e110b5203ec3c287810e621d2c7e083650182130421a81390ed61a3c2ba8848823b11ac305815303861c7c38c86c90e2a1e1c37d817d1d42115c15980fb0a8e04720b7c33b06822b2a074c0470779036650b8a03128a272c1808f6b142a14342258a13038e38c476783d91432282c2b790d10a8e08f418640cd86820362065c0cb0ce6262c179899a81971a7c4d940519a3e01440668f6b019e099c10f80cb095e09740db853701d208dc15e818a819b033c0db8d1f04ce032c5a9825d043e033412f80b104b501461338d1f043e12dc06780e9019606c40db8051192a327464d8591099e2d4c110816f213e097a110c0e917e2326c06680cb01ba31ec11080b10062078c62540519b9603a419682671a3e087c25b80e9036210cc02882db009e10f467942db87da10ca028c26701d2037402884451eca33b2028c2770066099c10f84b7019e032c0d881b701ba1644110805116a6352c672816f05b60902222c21f096e06c421ec16f0fb2097a219cd8b04ee35521f6c0dd218106a63f081a884eb0d8c043869481fb09d407e89ac86d311245bb410b87da426c085428185020da2216c16b1e15002e0058288884b13cc224844d143906463408834804f009c00d81230321107661d80e11af5062601f841d0311107e31690e08833051c5ff440f83862ee2202c62d09ae14e2040c07f0101100e2d581898312401a1ffc2110a690a4e2b882928733054c77b416f85be3a3200ec01d02dd04363448df6812f043404b430f80fe0e620cbc30f032d034e00c80d286bf08542d740d786be035a0b7c00f02dd0f8e2bd883885033dac14483e30501098619f86770bd6197a04ac09504c10ff639d860487e3147429443ed837e07040e188ca87c701fc1f1823d1d9e3f321f1c4e307290f7e03f8e4287a70ecc16e43c9842a0042156cd39055a355210bc14b0446085a172ce6305c90a8e1518f1480eb136403a43c190c627421d8c3f521160fda1d6c01105e90e6e10885a0870b08f402a42b781f2098e0b98a0e83eb1a2474741818826102c62e40a9815202ce03f83948153159403f80ef00fe3dac389807f03ea199400085550cc20fd428c8263031602c405480b3042a3bfc000823703023cf47f181ff056e0c7a0c0c0dd1d06060410941f580fe0e3c00084e3091a13e40fa418180961ec40ba81812026323a108c5171ed608442cd8599002a132c2de90ff0589084628f82108703088c5ae402f8d5200ba155c41900620aac1f14003828e000a1bfca1b10410a5614a828285330a641e042b98056080c15c40258cc600921b4c05505110d560e480e2868b013c10c8216868708e40084333842a18f206fc1a101be05f2195c24101b50c6e34184e50c7e15442cc876907e10c5e18b831a861b0c3449c42df819e0b7a190c39707710c6600880da861b0c6418689da8633277c18c89dd0abe11344ec431b86fe0f642f883d0863338fc4ea82ff06d6071c33e844d13b240f4358848107b2237407289d6862f0dfc332866d20590c3622589de86170f6c6fd42dd9d5e0b7216fc01101e50a9e153839485bb004407742d588661d347ad42d38d723b82159c67b0c7109c61178010844f11cc1f28425093a19a482040398072378210bc0331c39076e69a8bfb044e32220c5c18b01de0ecc356418b872a062c0778eff20fe08c415d81db0a3a14640778eff0f42000405a804703a63c8c84586ad1c620ebc33086650a76198c2e241db819e26ac222858083170e540ed8eaf076602dc77f80b5042a0c141838ecf0592138c7b5827f1f1a10b4201818b09c1076e75780b10002074c07982711dfe38bc71f8ecf016a027459282c9042e044435886ad08ea360c0ed42af83a63ab213fd0e71f9a0692094c129168e0cdc5034265a0c62a52112c831153103ae35580ea842f000468f82710f420abc7c241db954a2a4454f885f13b106f63f28e3c83530784033802a834b000428541038e72040a0c7cc8d1a922104765407180e200d47d7418989ba1a5a0b1ccb91b5e30447ea8cfe825320bc19983311445043e26f8b0e8207058c0ee40778b1640d2032c2550505017e328883e803f0b542ce4015802a139c02f8065046a0894081801f042a01540008307057a0b0403b8b910bae0e341c2836880ef139c1fa85dd0bb2439c2b38fcd0352148c39c807709c23b2c1b68c891896320c649872501f216c418686e70656394a00ac05f002a040e02f8065046a08bc00f812900fa01e410a805500020c1c0c482c10206043c62c840f07fa358c7d38d60821f104c08741018202357a081c2c1057a139c2188589044a085c1328a11037a09fc0ed84bf0bae16dc08183ed088213d40d7900b09c2062c055818e8313019402f8215046a007c2c48129142201f400081a50ca630b406b81891cb108962698c8f09aa359210bc2b3044a0f7c36986d50d221a4c10b8d6f1c4233c2112c22519350ace6ad8ce71c421cd43bf8fb31ac909962bc844e834b) (q (ReplayFast.packedGroup 6 0x1d9406e80bc81530f24044c02918b6105413440878052171c1654029810e357c64a80291d96085400887ae810f26dc01482c1011100a60148d75010e0fe46af4087805235d464a80871a8202a46be85a909be18042e887950e5a062a054cc95010e35040148d75057e34cc6af82d51ad61b841c58c02810f325404382151d96357a043cd4f192a0b046be80291aea16a41078c03010e1e7c6bd84e307fd021e3ca872d1fea357a014c0291aee021c2058d5e810f32540438d4f1db6437a043c0870582041c059848b002a01fc07780a920b9021e0148d77192a357c2058ecb042a004423c4029810e086c11f80151afa32546a080011abe01044db84e31d96178c26283b31016169c01484fb0f7908fe03f8e0b01dd086e0438c951abe01044db8d7b1afa3d6c39786dd0435021e64a823f010e357a11fc5b708423e92043c3c31ae235ec2938f7f08a62f0c3928731073e021c7058c34843738646a7418b9eb6357a044c0890c3902ce00a807f01660b040c540b385ba02dc7b5870b016506262d48188840f322c32e801b062244020fbc8cf1362266c73689a683eb08cc008403f8082093a01ec03f007a2fd203bc47300ed053623f86211e621a6202ec0c10949016e33f867b16f100be13c802e80af069400a814d00b639643af81af0af215dc33581f5218a1a24000855b09960e547dc80110a0e12f402b405b834a017487581a500aa053402d823f00b605341a1405b8baa139c0d2805503320534195805b03ee086c40c8f23035a09fc11282ad09c107de2738001029a28443af8e590d1207d410381f70ce206bc2dc82e2825304a422e414d829a06961e986ac829b17541088055029a1204135414d8baa43ac71f8499093619d433181ad035e06c400a805509c608447e6906b0ace14c41e7870b021614f414e81a504660e2c1db880705d20274463875b01fa05341ea894e834b015427182111f9a41ac2b38531079e439c00083150e1608541ae8fdb054e110402e81a51efe08941b88c571aa62ffc1558d4886bb084402a84e31f96159a07dce63087203ea1abc77120190c9624884ff11ee249c177891481c32d3c4d7844d16bd00e61cd85a2805f038426d8039161e1b6c003802e86032a6c4b582ff151d07160e481c512d10b9670083890a020b920a6c6df12ea2ad2011c0dd00aa162410a80dd00020534385802300b90536286821501ba0044603801502990be60c0883285bf00cc5f742d781ce193a052c74501490ad66468d4918ae101c6a841df9a62358467381df1ab509860488f3684973eac64e4227800207da10ec28b06ae0872011c63f0c82008c19240e79896318413b8c5680af08e4120805b00ad033607380cc843f039c13041eb81ce0ff20ddc0e71ef506ae0738f12832f039c0d5416f81ce1dd208fc0e70ee5046e073876e81c7039c3b540d981b21fb464740d9808200f462c40cf8846422a03bc2270cc619840f540378c5610342b4400d801a38fc565400d80ee00342c48ae90192241c0e4867f0d1225f40678a35052201bc38f86b508962b8c18b8ad7222637f4060846513ce038c3cd85d508ea2bac5728335006d033e064800d043e29e44838ed90baa279c575809f10be2b9423a911280ef25f400682ed15d20d5c17f830105f22b2c51a8ab70d160d7431a904b035e0ad2006cae9019e2b2c06c800d15d22b9c4be80c9120e033c565824b00ee29e408f87190f0e175457585ff023500364be80c9120e2b9c0678acb0496047c38b816f15d219f400683d50b1e2b5c2ea83171e3e2bac571872315c901de03b80c900aa3ce203bc9e7032e25f403b85d515d501de57380cf15960324483811f0e321e1c38b81c902de2ba433e824b00ee03940dd40778192241c19a81c90cfa11d416b8ae5092601dc0cf424b95ce033c56580c9120e2ba473681bb88962b5c18b8ae2832f033c5658ae901b30bfc4be40cf95ce25f4064890715d206640678ad706720c1c51a40cf95d20c5c0cb40c9847a0b7c06c824b06ae0324067414f80fe3d2a064cecf019103b602880f2819301fc1a581d301de0c3c05a80c9014e070c74a871f0d92074c07780b1013a1ab406d846507661ccc0be8051029e06ea067c07f1ed603641a58ae7019e074c076809d1d9e3a74179832388ea1ab20b0c02b07d6058216fc24b14f2074c16f4311842a3b2c69d424ba0c2092a136c5db0bae09b2125c24b01650b5e23284751daa2b92125cecf01b225f4575824b1ed62b9c03f82af15ae15bc284907f1ed62b9c06c8a790a8e0c42125c2ff15d1036643280d8832f112c57140d987be2b2a064c07f03a603241578a0a8193032471789e681933dac50a856f128a280c0e38a170cfe0bfc19d80c906d61c6c38f87170e021bbc32b824b032e27cc22580d8832f090c0648497026a17ac16b8f9b0ed60a840cb814f0c0e0c8c4fc40d987b2085406c43d9942607c4818830513950d8e33f8463081d0cb626d8e9e86370c340e181c111f9008e011831a864b008c37e43138046144a09ec0230279081e011852c811b008c04641f9804607e20ddc023037507ae79a83e5187101860118183104e061c0304109872a07ac2da84e51fda2e5c256831304ce081c02380bb21321db40cc81088627008c7f58727202206b40db8313040d0bce5b38b6d1666217c50a42db9b26) (ReplayFast.packedGroup 6 0x27402a83bc818f14245b585c7172e13947ac828f161102165b580ab0e361c0438f89b106762db404280b5802624b48758a150382059c18280b4810b26c4009892d21d628540e08167010a02d65848135033a065a055d0eb081e2852050cb6b13620bfc0508b671362004c49681c916d62ee438c87870e2e19fc19d834b1146112c5b18317169a03042ea90eb16da0bcc50a860b013e0cd40cf818708d610dc2608ed7026202aa050c013136201641328b6b0002112c5b184752086126c3848661035a0e1c1d4846108be05841d383e900fa01b61f88394802704dc0098ecf16d9004e0098b3313621b0413282fb1666004c06e89b104ce0c8c5b3867b038e0a4438f86c90e2a1c643c380a100da2852050c60b0cf6071c0a9833508d6061c42f82d5022e05ea036c00100d9004e063848b018e072c05a80a108fe1164064818313622ccc0e3800116da09bc38b86ef022a2c7485b8013024e2d3406a83a101bd04560e5847f01920a2c0a68f6102460fba063c0a1030626c459981c701920a2c50a8ecf16da09bc38b87070b0a2c74063846908ea3a6a063c0a10192060c50a8ecf16da2ccc4d881c704de1c5c38385851f922c72050c14f1d9e2d9c50a81531666060c19880c91362071c1a088a316da0bcc137818708d6028438f87171daa1b24377827304f63b9c08a82750266031c0cb4123824601fc83986ac824706940918aa1016e11d41dd4123936204dc59981c70192048c5a686ad08fe11f450a8b6d048a09bc58e87170dde0acc773413783a2069403f80ed047a2a82097c0ed030501668758a1500b2027417d892d0392027c0e68aa10cf60cd4814871f0e321c543c38385025e2d3478f8b67030e11ac30584a105a904be17d902900de0cec0b6812f026a04dc5848b630bf206aa02cc2fb00b21acc38e840f16d50166496806f06aa03045a6831700b22d8a0e6c5d516d906ae22083db086e2d9c23a83bc83432ccc17983551e3e09e2042c1ab13622dac17f848b142a068469c8b1d0662021455041ab8d0e2cca0d0c48b04a634e20cec19d20be2cca0cec19d034224b405f800d01822d347868b1d1e4e07c4714824303562854166834b064e1f0c12d908d16d506ae174848b039a2db4599867b0652096c1a841a38e361c0438f8335125a072419d816703562c2412f8197026e2d8c82485f903462c7212fc0bf018200340ca8b4c83571c6c380904f1ead059e0a88153163a2d9c0b3854104be2c220d1c1c90c1a068c0d5871685d30bb472f8b3305bf26c417f8b6a85b323fc4b642d5830e429422a8ed485731ffc27042b384863f22156c3d50f650aae2c6862502dd06060c082f91ac50a764a086bd126d09964ae826514b611340614299813a0c82135c48f01764272132c48304ca09ac531426594de0994232807714d23fec23589ce84d7257422580c284cb12041fa8062822f045c3d287848423196c7c38f7318e107e6141819a81530a2405487628337146c28b82110336147c132805f07721a24821810d03f218d47eb42658a3e066c7b58ed91fb63aa428d8517042207e671f868900220434184863516b20a9a0cdc2110335079668f879704ce07940cd8fe683cb15dc34485a0802b069400a40fd918e1d6c1ea80fc83af164401441bf89b637520c1caaf10ea25bc875830d037e17545588183152a09940eb8aa1089a2aba0ebc1d71dc21c7c38a885f08d63b54751809d0a7a0e5c13541d780ee2aaa0c1caaf089a4064550407b9c7e01ec0c28182830f3b847998ea280f70f5402a81d70b120004791903d0906082c70f81b10cc61994061809d015a02e40c381e500f60a64401844b14ce273442f8a4680f70f4403d838c83cb256c5298317089629820c3c0c307aa3c7c03b8955089629420c1c05503ae236c47788f90c2a060c1cb88c10186079438f87151d4623d403b844b11e5060e477805503ae236c1dc83b5013a123423d88f910be23d2091c3a10e0902ae2d484d70e1a38442b9878101c61d2c2f7836480c3048c0008183030e02ac03081f9071d09fe1d283b8808300d40208bf0804f198415940138026009a0e7c61f039d016e340805a84bb010416f41e5838e097200ec01b0039034e0f282b88043008406941038002040a13cc0c11699037e1e7866b1d49030e71f80c321d6175406f40859cd2435c2fb85f30109075605d828081873b6434480c3208629aa061c0c30baa29c2061c9d112be030c0ea8a4a81873b8438f8715066a070c0a9846b1daa3a8c42f80c30a7a0e5c04e8a5d04d712041dd40df94e22744536802914963b8438f86c912be0cd40e1826b11ee0f5452a83171e3e2994535813708d6037c260426b83a609ac232849a84d7292c19a8ee100fe1c7c364895f0d6229743d3904c84d315c41be4255859608fc86440c39dc20cd477980c281db03b4077424f9bf60a9a11fc0470501086e28b8842839f095418e41a984ce3e420c9c1c90179062e81881a920a9040633f867d152902f633d869b0c6d02ce0e78489032502a6332835a81130b646aa40718362443a014c071005204046af8c95010f0f2476540718052316c60181470202357c0388d7d192a1bb469982bd0dc23502038c02918b6171c20a8c9509be357c04380890152300c3218e2d028e000c30c8b4b132205ac1338d3300121844038800f0032)))) (q (q (ReplayFast.packedGroup 6 0xaa40f28c2d0fdd043608682f484c33274646862d193d06ce10a81b2817702ec18c425f81ce0524400425d8bfa0aaa12dc01117fd095e01386a481c30cbc07040c78b12031a129c02717f9048602b8120823b0cd408e410d8176043206ac33f01a9092e33e85928147286c051420d8e4e3c1440240a9a18e0832036c0570506009c1ac80a90ec6219c0364227858a028c16541c3815a2042086c0570336167a042c05702190206021808080db15dc2be822703860ac404f8f9f00d900fe01f825d010901466168f7900a104c61258d6680a3300467386ff068900ae028813080030004015424580a20b6207ec05101f901ee028807a83ef01440fb423d80a20982111c05105450886028831a82170144085421b8002209a0fdc00107e107e6000828c83e7014433341ef80a20c920f1c0510be907860288f1883bb01447ed402d80a200b20e9c05107c10746000884c802f000400b41cf80020d3a0e6c0010699055e000815683970144463413f800204fa0e1c00104f906fe0288f36836f01442a541b5800207ca0d6c051119d06ae02888d4834b014448141a380a21f4a0d0c0510f9d067602888e8832f0144475419180a2230a0c7c05111f9062e028891682ff0144464417d80a2242a0bdc05111bd05e602888fa82ef0144488417580a224120b8c051119905b6028891c82cf014446c416380a223c20b0c0511261057e028891e82b70144492415180a224220a7c05111890536028890e828b0144468414180a2235a09ec051122504be02888e28223014445f40ef80a22432076c0511195035e0288920816f014449340b180a224a2053c05111a502364918051829e014203fc393027101467678e3f0d5a014403f81d3011a00547b580ef016e04ba028c07f01de02dc240813d00a2023403f80ef03a6000418780b1014e38c40a08395071e198c013838701ae11041648111087d029e076833707c6029c224825681db023403f81d3002a03b41b3413d80fe03bc0e9808d002a01fc07680b706190146046807f01de074c0008015028a288c35880b714320c342238051143e04f41c78387087d05160a2808d00fe03bc0e98015016e03b454c414580fe03bc04e84650d02051423a80b713760f8c407414580fe03bc04e81c308ca023417686b108ea02dc0c8871f0d920514826817d02a62da20a2c331014e0e64556413782a63a8c75b8178826734ec647822318010236099813700fe074c7178f9705ba078483682af011a398c07d80b1031504de718866506f2198c0e9813300fe41b43ed8443054d04ce11e807f0d49016e49b87f9068d01562b089c106d22dba016c17100aa016c467401f8002015c00f802d0c8d04c603082a2824f0bec74441239ace18b46b4411b993631ec64e8c8f01d31644540402b876a0ef4049842f0fd2109c074802b0706172a08bc14b00e900e601c82f705fa2bf208ac0571d69040e02b8eb50021040614e852b078103ce02b859e81c3183436140df89be06fa06ec26d03f60a5206ac5eb023503262e68f4e818f1a040808a96816b0b9c171864b172d028e11f81e281430e141bf4071893201c424d409584ba07ba02dc81311ad0156224844d126500f624c849b0cc6424a01ccb0705de2cb2016c0010d060b4401c4027a1d60af401e8055004e085411a8307005a0fd42ee80a3039e063c05083e2805b00f415e84e5004e14640818307060a08d428f821500aa0b0487582ed0a12031c12180010b8e077411085b70b661c9c0d681b5036e057c220815d093e016c079866502160a7c04a8281017200a4148815b0e2e0ad4377802d066a038405a8ee7122102d62638e6d161a0d8a016c4250169009e01384e50059009e02a803d057a000400a84e50a2e009c18f81ad036a1d842bf40b592763b9c4a14055807a0af4272823109f6015473e8103049a066a01ec4e5007a08c473e80550abe15f42ea868906250156118805e807b38fc01e82c121d6083c02a80a30baa0e44055c41918ad028e10780a280ab00f4875801509ca12dc25f80c70bba01541128e1f147e0a0a02ac4b7041e0b042008c57028e208c5f982671712066c02a403d815602d401e80c78baa2e5a01ec20f096e0b04875801507ea17742768c5702c600f4063819b1c5608543c840c78a46099c06385890a92148465740c784ce12dc71582150de502d60558307095e15dc3458038815738fc107800121d6005427280a30baa1784055851f03360c243a38281143602e40f940ab89ca1784276863b042a1382051c00109ca176410d83f10a69028600a82c102ea051c16b409f802a0a240cd4007800e028a042c03d189901b600a81f880b33fb41754055842a38aa009c9b1002601541328059010901564d890eb142a01540c180a1066e188c5b58013125a027c000905f16660bcc415871f0d9202ac58e80c700d202d4225817f16c611947b08e9b07d20e9c03640c7802624b4599882b0e3e1ad431190eb142a027c0d040b5828e26c2055c013125a2ccc415871f0d6a1b248758a15013e188c1798337038205440bb81a11e3e051428a8b4c81432db482c80a11665015602a80859c7e2cca02ac2df16d626c402a844b16c5015619d8013125a43ac50a81c113622dac33f80ab0e361c7c38087990d920214311833502ce02d40d180c70596044c0bd817708ca) (q (ReplayFast.packedGroup 6 0x11ac076824b0a8e150c29f818f01ee1d643ae87150eaa1d04365871101aa04f47958dfb06ee03342f285e70d761b4439686e9020e0e5c7ee83c71fe6031412481590316105c1fa848106da34aa083c12f02a611ac1dc8e1f013a057c77b8072819b15bc08f80cd034e0cf40ba83c703160e5c1268e1f082d03de875812f0162182c071850d00ae19e475190a5072e0f6c6fd813d03de0cfc2f581eb07f6387c0af40ed8c161e3c3c58715043e4294185813c8163038c2ea8b470baa26940768317020602c419c8b2e81e7112c08640ed934a112c59f40e381c6030c1328953005201ec2268a4481cf0f5401440e38086289a053c5d5138101ce71f80f3035603b40738073014e0444071811d1dc1038e073811101da0cd403980a70282042c07185cd0179038e03980a701ce044423580f280e7038c71f85d502ce039c088807301da3b8438b86ef029e03dc0bf8fc904863b9c78f817081ef17540b380e7022201cc0768ee10356053c2b880f7028101ce03980f38baa059a039c0e7022211d472780ed01e640a417681d3039601cc787849c81ef1c643c38717035619e4073811101c206ec0d685e900ee0512079c7170e0e11d407381111ffe05fc0ac824316c1039e02181d50321038e021819081a317ec071406b818215bc34081c906761c7c38b871d0d6a1d0c3c582ad078a165403584eb0a8614fc36785110c121de407186910bda0d82059c08317f902ae056827e81233b8439083350d020cec2358ed504ba064a041c0111a76020c10a841a810734ec1fc840b0cba0fd402b8011042a01e40418b891955020e00882151a76020c2d28b891c16329a041cd3b09b21d147c880451a76329c61081cf2116020c216408986020f540f140638052010c031818280eb018c014406d8086060a031c0851ac90136149869d0099010e02b800700c6151c87581cd01ce010c009841303b5010e87581cd04ce347c02180f3072a120470f8469085216dc013806d04ae07ec0fe82590755010e1478d1f04ce010c008823d00f2055c059828f1a3e024410d4063851e347c048826700c6004411e80790436018c0088215000e01d413b84e080eb018c008821501e6036403a802704e2046a03acc8f051e347c0488011104203dc07380d11001018e079828f1a3e001c03182670112009c036821502120fd40f980e704be041c2a280ab17e2323c4c8800900e902ae003827716ba3522044c1f3000e018c04480e701562fc40a381d7020d02ae003806304ee02ac378810681e703cc0f9842f090203ce14780f302e60a44003806301ce360c06c81810026151c0b0825b191a323c64b861b06e905ce0b981f381e60a3a0b9c291000e018c07381f30302004c2a381610592425c229847504b605cc647425b800e09dc6a48ecb042a01bc12d4291800e356413b8c9e82e7323464c817308e107ce0738007069209dc748411b823600a20f0c1d70025076e64782771a910736133879703c2347a0c0c9b50a8e004a031c0570f2e122c13381f303ba121c02b8063039a0ed2031c48b04ce120c111848703020a442ed848b04ce120c111848700ae001c009854501ce018c10a827d00da0af415c81db0fea0adc3ce406380ae099c24584830446039c00380130a8a121c0318295057209dc0b98c8f00062fc214ac2910916099c2418223004e0dc44a2899b06621382148c057090e1932147c0570f2d007e6058bed1bfe3002009c01f0025099600f826481fb007c07e4183803e060a0fbc01f03ed0a3600f8e2a84fb007c1af427b803e14d213cc01f09a103c600f80f084eb007c31d4273803e1d6a137c01f095d09b600f8e7c8357007c0d5424f803e2b4210cc01f1301079600f8adc836f007c4de41a9803e2bba0adc01f02b5066e00f8a04831b007c5a14155803e2d0209dc01f15ed03be00f80ee8263007c5614121803e27b208ac01f1571043e00f89a0821b007c59d4107803e26fa081c01f168903fe00f8af8819f007c579409f865a3eac2938d5c810f1f9c64840858b22001a015c43b023204b2003cd67000e302404f80851b1a00ac1fc840b1b02361c2db8107008a3fdc0674085882200ae64e8007010e3022003c0690056001c1208d4521aa362c30180c2800f02143cb809f058236340428c3b193a00cc015806921aa362c70a86db0d521074003810e810b00ac03490d5013e03cc098402b813e021464e8d67006a00ac1fa836f0e5e1b747c380f380c2011c13381b71a3d02166b3803500560fd41b7872f0dba30ec0818d6700560fd43708c9c8057359c01a809f010a361c1de840b06de327439786dd01fe00aa042cd67010a03cc20e40859ace027c0798c3b077202140aa81ad0e5e052c36e81039a8a009c6ab8c9d02763632079c09f031a32740d48222813f03cc0818d8b193a009c6c68d6718c240943cb80f30206362c64e809f181231846b380271b1a1bac10c8cf3204a099c0de814700062d2c0b58d3703ba1842081cd67193a027c8698b8881e7027c6308c091a8a359c1c08c9c813f359c6308011042a2d7464e408588220fe46c683c31b01007e00f80f280db009c18c401f803e04541d6401f813e040c00f80f305ea048428b851b00da066a00fc10d05ea157c04281150612007c023908b0116093a00fc2f5022a03cc1848057021a009c2af801f0592) (ReplayFast.packedGroup 6 0x1b410886db0e9201a4059801d00f201f41a1801d0332015c5c4838d005201d413983d7208e0efc07d8a1b048d01b61e4801d046a0b2c1e4801d00ae13940218233046a01a40cc8029071602cc02e80fd087601ae0408071075e0a2202ec5d500b300f4240805880b7010c7c840238272007671f800d808600740ce800d0186008c2268162803b43ac061800d008600741868023089a272a00ec0c3001a000413284b30e321e1c38f87150d92071c34080430baa016c240802306ae28c481e80e50cc2199400e8a29058e28b202dc0c3001a000413284b3038e0174226805b149e0c5c04c405b8e3a1e2c132868107aa15bc05b80e500b611d452c405d818600342ea844d14bd016e38c87870e2e0cec30580d1033d008e05e8264801b38fc00682650baa258433c8073000207241c2805b21e2008c49b805d12b6200c14c818680bb09942ea89610cf201cc23a8f1f01ca2552011c00100e609942ea89610cf2016c87887190f0e003424287ad0186008c4ab405b800200342ea8961066a016a011c0c912b50036021894c8017002c03d905f00460174006806b159a01dc56784810baa2b5404e824f02ea002c13589e308d60c5c2dd83d5159101ae0118ad3089625e202ec02312f21134569402380ba01ac048802304d624ea011c05d00e6008c2ea89851dc21c643c3871f0e2a1b24036806b09020cd40e48681003a0332036c05d130501ae006806b21d6017403981c900461a0449d8ee1011a01b2035c5d5130a017602e85d515f602ec02e85d5004605dc57d84b3038e1a0481e8f230902198c07281af15c21ed42258af080bb071c02e80c10c1601ac19a846b030e033c76b406b80ba010c0358a7d04d627ba035c06b004612cc02e81c70902035422580d721d601ba06bc48513d10356011868101c9030602e802300d6071c06a80d7096603040218a7b04d627aa06ac05d004601ac0e386811dc2035457a8481019903560e3806b1dc2017423980d50183112c06040d580461a0478f80e515bd0176011806b038e002c00680d51dc21134046871d10a6215c57a878b1e3e2b7c1ea805c81ab035400640d7808629f44f787ad15e9035622690eb13dd01ae0a6806b0175033e1cb853d1c3d01ae0a682ff008605e4011826b02f640a419a871f0e321b2438a87870896007403540cd81ca0332060c48100461a0478f807701ca2b62036c97f1e3e11d4072897a80d7054403b817c80bb01ac05b401d88d61bec089801c8047008c2ea80fe80470174090802300ba048410c80ef039201b4006813b05fe17343fc80c10c1a0ca435784670f5a033a02ec21901aa045417890290e2e04d407781c9067604ec226800d00ba112c0d4405d81de01dc18b80cf03ca054c02e40d582760864226800d05fe112c0d48077028617e4220822b019d03360668adb12f601dc2258ad8819b3c7c4bf831708962bb2060c0c121d62782060c9770182069409885d5158e033455e8ee103822b1433e844d001a120481e8f23070a03941da866503622afc1cb8ded030e2b02066c00b20be01ea060c04314e502760218a748123010c4b1400b842a002a037c31713c9017e02182611f22048c1b3400b9c7e002a00ec46b0039002e02f80ef000204ec03d82fd012206a418b81e5018207245dc871f0d6a010c0c18011043201bc0938355013a002a048c44b0431017e01485d50002010c02f817914fe07241ea8a771e3e29ec53e90eb01220c3202fc011019a0e541c28007008601ec013805f1012205c0208e4708221cac39487770f06101442040cd800201ec42e80c580861e3205dc44d001901ee03d90eb138901ee03d8e3f000101ee01485d514763b8438f8715032e099405d83d514660c5c78f807b146e28e41ee800c8177010c51240b9847e02e4008805304ca02ec86480bd80f600a205dc4e504f502e605d805705120c6205bc56f0e7902c601382c8811b3b8438f87150d920cd4236860b017a1bec204816481030f343f183ca8073065421d4023808609ac0c1401d8c16429472a83db0b8e10aa000c001021e008c00e80128047000401181550baa040c0ad80e3090a042c0cd8057021e03c4235820b1c3e01bc04e8397026e0044089839504a61252011c001031a043c011801300ee03ca011c001021e0076226818c800300e418b800107ea0572000c039062e023401c8f1f062e007459a903d1e4612043328057036200041de401d80723c7c18b80e3004602c44cd903d1e4612041058665036200060388001003a1334040828d072902c6071802300723c7c18b844b16620044240827b071e177c0004039807202c4594899908962cb2058c02900720f54046c0d700e6112c05b4039807202dc0738b2c807300e404680770161023604680e7165502c606680e702be11340738072807310c402b90eb0162182c0628a0108d602e401c8ea3072e387c066cb27089a266201ccafd0bd6038c01c887b10ee05b428680b10cf21d5c3a987150f321e8c06a86050c6615ac2b685cd0b9212ac35d8b270ea21cb4240845106da0c24041806f182902e606280b102da43ac50082cf151e015c7958dfb070e033410583e70172070a066c46b02a637ec1ed8e0f0ea61e8c0b682cf151e114c59384c301c214bc58840c58ade02c4305845301c6143402b90eb0cf2039c0d1812f0342))) (q (ReplayFast.packedGroup 6 0x4e06280059c7e000c1078385000a000c013800f857600ec017805f006a01042088402800b001400183850506147428c8027060a0b244338039007600bc02f8189003d0016001826f004e0bb42848385185a00741849045217e0a0c1408049009a00140fb86c70065001600180270929000e0028199000500160018303060e003c008807e8007000c02380230c06006c176801303e200141208069070a001c10a823f1e72009484590af003e00d400c82cd1c021a34016815d0df21a4c1d183f304d100661c28019000d009600182ed0026008c00d81f1000a090409280a08047000c00d82ed002607c40028385048201a4176801303e2001c02380390c0605244d181b7028215c42c8837c800b007400090eb020203c40e982fb05fa029c2b880bf000a3b8200dc00305da0e14003804706660074005801983ae09ca009c2390045000e0628003070a00c4311848b1436004c11f82c1211600940e880188027004c1c28b5b007600e400d82bd006a03e41318487006d006e02383850036001a018c03b008e000c1c28031058200bc02f85ff08222dba018c03900060e14003803b008e104c0f0401b807200ec017841f0025000e0c280c507ea0e1400182c1057600bc01a805f0b5604ac01d4003870a001c0238039000600441388215005600ec06c80e90051000e1c28007008e133c0198031008e0fd40a3803b06e6000c4c8872f02d60024351839d00361ffa006c00d01d5002e81c800a809b3c9c005404985163e7a023c00d193500fe006822c807700346474039801a312a01bc00d193100d60068c88806700345f8402f801a327a015c00d18f500860fe800a803f003464b401b84f2143438140198baa015200bc035096a18ac25484ee80270034646400f860e0072006c057001a01c400b400d8086003c0068013000e006416080170036016c6988c011ad235240198e190db21b5c3bb8783006e10146de82751ac60a6c293846f1ab9006600384db008600340098021004e006200dc04300260a5a00cc0950db61afc396801f185a3bc4327803b0dee34c200bc01d001f004c007821517123002007c057000e005c0cc8017042a010c0078b89003200a401c8d3a801f006471f8017002600cc10a81ed0db61a840218183001615c41a0823703e22e2436980f509b600340638d490faa00ac698800f005e085c7cb86f502de002416685ad0549006614480170026003416282370036286c141801903fe03740fc81088033005c00d82890032004c00682c5046e0a0c50d84e5008e00fc0338f9703f206d40848487016900fe009838e805f1494314832c80571f5422d80868037005c00682c28033005c0098240802f005c00c82150026006c5ff82772109006600c801b80360854019802e803700cc015801b008e018401f83af002a00ac02182c1042a017c04f403f8056010c1608015042a0ec4036402f9c0a07b2015c00d016200860098394803730cc10a802f005100660098c00802f0054003400f8ae20132006c0430026003410a8071002a0aec15e81bd012a1b6c3968c2d1eb6202471a838e801b0074021800d057a00540de801704620aec0098050801b005c0068013046e08040fe800f057e16e42728057100a006412890e9040e0664021843a801f015c00b800d002608dc100800f0a3a0062007c199001a004c11b81fd008606f40f486d90eee0b2c00d843b001d006e0068013046e07fc02b80a2802f00740068013048208ec00a82bd040213a400b80198562201410e825910de3b8a00bc00d0026090415e82bb002a1eec0218f8d1b0601b2007c4f71f1a169c16d85971ef20122006c00d002a004c15e82bb037a010c0078c2d002e02a4778880900a1005e616804300263bc43fa801c801f010c0068015057a06f415d8013042a0c14007823100a1003e00987d6801b43ac0cc800f002e0afc00980db0086003412a802b07ea3bc200bc00f00a60b2a007ce3f00260064120823709f616e4272880500ae0854021801704260084007801b01a601940ee843b0c61005e02182150026006415f803f03ce1b5c3c18241046e13ec2dc84e5100a148c02b82a10552005c186800706e2136c4b4896705a6153200bc01300320afc11b85b9002d006671f82cb020a004c120823709f6085402180630426006404583f500ae01cc0ee843b014901ce141851d012e08340ec40638596004c11b8215008622041018057037a07a436d872d014617541128bff1a923fd46ac40499b421e7c6d1403d890200f200bc2050552004c00b804900c602b43f5828680a7004c00e805304521394136407180863e44015406385c204fa015c13300270f2400e905f0026010c0c18063008a015c8758071171201d410581f5041e00ac69d4071a1d6015c11181bf0126387a009c3c9003a018c022826700f20e145c48f3900de422c038823505820a0406f81e90dae1e0c03a801307ee371405783af1c221dec251407180d202cc0318045079200741c28f3900f201bc857908b1c7e2e24133807103ea0e2c0ef4071971200a45ad838d00ea07a413986db05ca1d24104406f870a07e405680ab050901b676580071ad2023c41e406387922e2400e8063002a01b403a83c91712010c11780d9036605a46734039830600e4044406387922e24037805700da018a037c3c904ce) (q (ReplayFast.packedGroup 4 0x24002800f0076009c01784110086003400082ed21d6002c859871b0dca00540038509003a00fc00b8003090200da004c043001a003c02380150011003e002800e8007000c122400f80060c62006c0030305002e0018220800b001400a82150016009c1188235007600bc01580331fea013c39786a3073a003c01c400b8006001400a80430306011c004c0850051001606280030086060c063800503c610ec0e285d50a3a015c0038009001600344b490eb00ba209401481f100420d4c2c687f2801b052c019400b8a3a175411980588013000c02185d5001225c44b4860121d620946ac4009800a052c0018043087600ec0178033082208cc01e85c2800b000c021818300ae06e4001823903e2010c0c181e30876002c2b8869d0dde1c5c0028603008d0016001804303c6060c0638a9721e217548758128800738fc004800300520034272800501060e2c1c280110466017403580fc80230044004400d8012004c02280050106000c1c281f5002201e479c806f094e04b400681190195004e00282ca80130e141418003000a0a0450d80130032139413e8009000e00cc01d8117009607e42ea810880130014001801909ca09f40098385000e00cc01d803909b2026c00481168033000c00282cb003208dc05c4019800a0e1450d837b044d) (ReplayFast.packedGroup 0 0x1c7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21463 : (runProg 6 (evenMask 217) (s21463,get4 s21463 0) p21463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h82 h88 h90 h94 h98 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4130,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,Z5140,Z950,Z950⟩,⟨Z2142,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2142,Z2142⟩,(R u44 Z3087 44)⟩,⟨⟨(R Z188 u76 76),Z4528,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5341,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z7186 u82 82),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z434 65),(R Z4797 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u113 Z2634 113),(R Z7360 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨Z697,(R Z4963 u76 76),Z697,Z697⟩,⟨(R u100 Z1797 100),(R Z5963 u82 82),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),(R (R Z7555 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5191,Z980,Z980⟩,⟨Z2169,(R Z6905 u82 82),Z2169,Z2169⟩,(R u127 Z3166 127)⟩,⟨⟨Z264,Z4652,Z264,Z264⟩,⟨Z1235,Z5400,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R (R Z7220 u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3357⟩,⟨⟨(R Z485 u26 26),Z4853,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1497 u94 94),Z5692,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2695 u124 124),(R (R Z7410 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3619⟩,⟨⟨(R u15 Z732 15),(R Z5009 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R (R Z6115 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7650 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5247,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6972 u98 98),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3214⟩,⟨⟨(R u15 Z309 15),(R Z4734 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1330 90),Z5449,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2535 113),(R (R Z7254 u82 82) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3420⟩,⟨⟨(R u79 Z556 79),(R Z4910 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5744,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2757,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2757,Z2757⟩,Z3684⟩,⟨⟨(R u15 Z760 15),(R (R Z5056 u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R (R Z7750 u98 98) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4450,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,Z5298,Z1072,Z1072⟩,⟨(R Z2345 u111 111),(R (R Z7093 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨Z366,Z4756,Z366,Z366⟩,⟨Z1382,Z5487,Z1382,Z1382⟩,⟨(R u49 Z2551 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3500⟩,⟨⟨(R u79 Z657 79),(R Z4936 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2797,(R (R (R Z7525 u24 24) u88 88) u98 98),Z2797,Z2797⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5090,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,Z6587,Z2107,Z2107⟩,(R Z3012 u124 124),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,Z5147,Z961,Z961⟩,⟨Z2146,(R (R Z6804 u24 24) u88 88),Z2146,Z2146⟩,(R u63 Z3125 63)⟩,⟨⟨(R u1 Z213 1),Z4536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5356,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u65 Z446 65),Z4807,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5635,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2647,Z7376,Z2647,Z2647⟩,Z3591⟩,⟨⟨Z710,(R Z4983 u76 76),Z710,Z710⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨Z2859,(R (R Z7563 u24 24) u88 88),Z2859,Z2859⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z5200,Z990,Z990⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6921 u94 94),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3186⟩,⟨⟨(R u102 Z277 102),Z4674,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u90 Z1262 90),Z5407,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2518 49),(R Z7234 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3378⟩,⟨⟨(R u90 Z504 90),Z4858,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1504,Z5726,Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R (R Z7446 u98 98) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨(R u15 Z739 15),(R Z5030 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1906 102),Z6159,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2920 49),(R (R Z7689 u94 94) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4341,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1046,Z5265,Z1046,Z1046⟩,⟨(R u44 Z2246 44),(R (R Z6994 u98 98) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u15 Z320 15),(R Z4739 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5456,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2539 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3456⟩,⟨⟨(R u44 Z581 44),(R (R Z4919 u76 76) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5817,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2776 u38 38),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3694⟩,⟨⟨(R u15 Z766 15),Z5062,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,(R (R Z6387 u24 24) u88 88),Z2016,Z2016⟩,⟨Z2966,(R Z7765 u98 98),Z2966,Z2966⟩,Z3986⟩⟩,⟨⟨⟨Z141,Z4472,Z141,Z141⟩,⟨Z1081,Z5304,Z1081,Z1081⟩,⟨Z2355,(R (R Z7118 u94 94) u98 98),Z2355,Z2355⟩,(R u127 Z3253 127)⟩,⟨⟨Z380,Z4768,Z380,Z380⟩,⟨Z1392,(R Z5492 u124 124),Z1392,Z1392⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7311 u24 24) u88 88),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3521⟩,⟨⟨Z669,(R Z4941 u76 76),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5846,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2806,Z2806⟩,Z3767⟩,⟨⟨(R Z886 u26 26),Z5096,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2121,Z6667,Z2121,Z2121⟩,(R u63 Z3024 63),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R Z5170 u124 124),Z967,Z967⟩,⟨(R u44 Z2150 44),(R Z6837 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z226 65),(R Z4548 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),Z5366,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2394 102),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3318⟩,⟨⟨(R u65 Z452 65),Z4812,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z5655,Z1465,Z1465⟩,⟨(R Z2671 u36 36),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3596⟩,⟨⟨Z719,(R (R Z4989 u76 76) u124 124),Z719,Z719⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z6022,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2871,(R (R Z7590 u98 98) u104 104),Z2871,Z2871⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4270,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z5207,Z1005,Z1005⟩,⟨Z2189,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2189,Z2189⟩,Z3197⟩,⟨⟨(R u102 Z286 102),Z4692,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1268 90),Z5416,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2527 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3394⟩,⟨⟨(R u15 Z513 15),Z4888,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1514,Z5732,Z1514,Z1514⟩,⟨(R u113 Z2732 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩,⟨⟨(R u79 Z744 79),(R Z5039 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),(R Z6203 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),(R (R Z7696 u94 94) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4358,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1053,Z5286,Z1053,Z1053⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7052 u82 82),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z335 79),(R Z4745 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,Z5461,Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R Z7289 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨(R u15 Z621 15),(R Z4925 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,Z5823,Z1629,Z1629⟩,⟨Z2781,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2781,Z2781⟩,Z3729⟩,⟨⟨(R u79 Z792 79),(R Z5071 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6399 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2989 u26 26),Z7839,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4006⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4502,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1085,(R Z5312 u124 124),Z1085,Z1085⟩,⟨(R Z2373 u38 38),(R Z7134 u98 98),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4777,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1400,Z5498,Z1400,Z1400⟩,⟨(R u49 Z2610 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3538⟩,⟨⟨Z689,(R (R Z4950 u76 76) u124 124),Z689,Z689⟩,⟨(R (R Z1735 u36 36) u38 38),Z5854,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨Z917,Z5116,Z917,Z917⟩,⟨Z2134,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2134,Z2134⟩,(R u127 Z3056 127),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4186,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z5177,Z973,Z973⟩,⟨Z2154,Z6873,Z2154,Z2154⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z238 65),Z4626,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z5372,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3326⟩,⟨⟨Z472,Z4842,Z472,Z472⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨(R u100 Z2683 100),(R (R Z7405 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3615⟩,⟨⟨(R Z723 u94 94),(R Z5004 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1892 u38 38),Z6071,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2886,(R Z7639 u94 94),Z2886,Z2886⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4302,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5217,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2229,(R (R Z6956 u24 24) u88 88),Z2229,Z2229⟩,Z3201⟩,⟨⟨(R u102 Z292 102),Z4726,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1287,Z5440,Z1287,Z1287⟩,⟨(R u113 Z2531 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3405⟩,⟨⟨(R u15 Z530 15),(R Z4905 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1521 u26 26),Z5738,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2745 113),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u79 Z751 79),(R Z5046 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z6294 u24 24) u88 88),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2947 113),(R Z7722 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,Z5293,Z1064,Z1064⟩,⟨Z2319,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2319,Z2319⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z344 79),(R Z4750 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5482,Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3493⟩,⟨⟨(R u79 Z646 79),(R Z4931 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5829,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u102 Z2789 102),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5081,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6547 u98 98),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u90 Z3001 90),Z4046⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4522,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1095,Z5320,Z1095,Z1095⟩,⟨(R u112 Z2378 112),Z7169,(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨(R u113 Z2623 113),(R (R Z7343 u94 94) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3555⟩,⟨⟨Z693,(R Z4955 u76 76),Z693,Z693⟩,⟨(R Z1787 u36 36),(R Z5872 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩,⟨⟨Z941,Z5131,Z941,Z941⟩,⟨(R u44 Z2138 44),(R (R Z6779 u24 24) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3063 127),(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,Z5141,Z951,Z951⟩,⟨Z2143,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2143,Z2143⟩,(R u44 Z3091 44)⟩,⟨⟨Z194,Z4530,Z194,Z194⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5350 u124 124),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u112 Z2386 112),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z437 65),Z4801,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1421 90),Z5605,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2635 113),Z7371,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨Z702,(R (R Z4964 u76 76) u124 124),Z702,Z702⟩,⟨(R u100 Z1798 100),Z5970,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),(R (R Z7556 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4222,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z5192 u124 124),Z984,Z984⟩,⟨Z2172,(R (R Z6906 u82 82) u94 94),Z2172,Z2172⟩,Z3177⟩,⟨⟨(R Z270 u38 38),Z4661,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1257 u26 26),(R Z5401 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2510 49),(R (R Z7227 u82 82) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩,⟨⟨(R u90 Z491 90),Z4854,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1499,Z5706,Z1499,Z1499⟩,⟨Z2700,(R (R Z7434 u94 94) u98 98),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u15 Z734 15),(R (R Z5010 u76 76) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),Z6119,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7651 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R (R Z2240 u108 108) u111 111),Z6976,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3215⟩,⟨⟨(R u15 Z314 15),(R Z4735 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5451,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z7255 u82 82) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),(R Z4913 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5750 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2764,(R (R Z7509 u24 24) u88 88),Z2764,Z2764⟩,Z3686⟩,⟨⟨(R u15 Z761 15),Z5057,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7755 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4458,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1074,Z5300,Z1074,Z1074⟩,⟨(R Z2347 u111 111),(R (R Z7094 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z374 u24 24),Z4757,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1388,Z5488,Z1388,Z1388⟩,⟨(R u113 Z2568 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3506⟩,⟨⟨(R u79 Z658 79),(R Z4937 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5840,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2798 102),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5091,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,Z6591,Z2108,Z2108⟩,Z3018,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4158,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z5165,Z964,Z964⟩,⟨(R u44 Z2147 44),(R (R Z6805 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z218,Z4542,Z218,Z218⟩,⟨Z1129,Z5360,Z1129,Z1129⟩,⟨(R u112 Z2390 112),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z447 65),Z4808,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5636 u124 124),Z1447,Z1447⟩,⟨Z2658,Z7393,Z2658,Z2658⟩,Z3593⟩,⟨⟨Z712,(R Z4984 u76 76),Z712,Z712⟩,⟨(R u100 Z1854 100),Z5999,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2860,(R (R Z7564 u24 24) u88 88),Z2860,Z2860⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u24 24),Z5201,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6932 u24 24) u88 88),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3194⟩,⟨⟨(R u102 Z282 102),Z4676,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),Z5409,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2524 49),(R Z7236 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨(R u90 Z505 90),Z4883,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1508,Z5727,Z1508,Z1508⟩,⟨(R u49 Z2719 49),(R Z7449 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨(R u15 Z741 15),(R Z5031 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6163,Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R (R Z7690 u94 94) u98 98) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩,⟨⟨⟨Z88,Z4342,Z88,Z88⟩,⟨Z1048,(R Z5266 u124 124),Z1048,Z1048⟩,⟨(R u44 Z2252 44),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z328 79),(R Z4740 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5457,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u44 Z585 44),(R Z4920 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1606,Z5818,Z1606,Z1606⟩,⟨(R Z2777 u38 38),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z786 79),Z5066,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6390 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2976,(R Z7766 u98 98),Z2976,Z2976⟩,Z3990⟩⟩,⟨⟨⟨Z146,Z4482,Z146,Z146⟩,⟨Z1082,(R Z5305 u124 124),Z1082,Z1082⟩,⟨Z2358,(R Z7127 u94 94),Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨Z390,Z4769,Z390,Z390⟩,⟨Z1393,Z5493,Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R (R Z7312 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3522⟩,⟨⟨Z671,(R Z4944 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5850 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2808 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3769⟩,⟨⟨Z887,Z5097,Z887,Z887⟩,⟨Z2122,(R Z6731 u82 82),Z2122,Z2122⟩,(R u63 Z3025 63),(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5172,Z969,Z969⟩,⟨(R u44 Z2151 44),(R Z6842 u98 98),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z227 65),Z4550,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),Z5367,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3320⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1470,Z5656,Z1470,Z1470⟩,⟨(R Z2672 u36 36),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3604⟩,⟨⟨(R Z720 u94 94),(R Z4991 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6023,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R (R Z7633 u94 94) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z5214,Z1006,Z1006⟩,⟨(R u44 Z2191 44),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3198⟩,⟨⟨Z287,Z4698,Z287,Z287⟩,⟨Z1273,(R Z5417 u124 124),Z1273,Z1273⟩,⟨(R u113 Z2528 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩,⟨⟨(R u15 Z517 15),(R Z4892 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1515,Z5735,Z1515,Z1515⟩,⟨(R u113 Z2733 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩,⟨⟨(R u79 Z745 79),(R (R Z5040 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),(R Z6223 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2940 113),(R Z7703 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4361 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1057,Z5287,Z1057,Z1057⟩,⟨Z2295,(R (R Z7054 u24 24) u88 88),Z2295,Z2295⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z340 79),(R Z4746 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,(R Z5462 u124 124),Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R Z7290 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨(R u15 Z622 15),(R Z4926 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z5825,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u102 Z2782 102),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3733⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5072,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z2029 u111 111),(R (R Z6507 u94 94) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2990 u26 26),Z7842,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4007⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4506 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1086,Z5315,Z1086,Z1086⟩,⟨(R u112 Z2375 112),(R Z7136 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4778,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1401,Z5500,Z1401,Z1401⟩,⟨Z2619,(R (R Z7318 u24 24) u88 88),Z2619,Z2619⟩,Z3540⟩,⟨⟨Z690,(R Z4951 u76 76),Z690,Z690⟩,⟨(R Z1736 u36 36),(R Z5855 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2823 63),(R (R Z7542 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3787⟩,⟨⟨Z922,Z5120,Z922,Z922⟩,⟨Z2135,(R (R Z6753 u82 82) u94 94),Z2135,Z2135⟩,(R u127 Z3057 127),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4190,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z5178,Z974,Z974⟩,⟨Z2155,(R (R Z6887 u24 24) u88 88),Z2155,Z2155⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z239 65),Z4638,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5395 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3327⟩,⟨⟨(R Z482 u26 26),Z4848,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1494 u94 94),Z5686,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u100 Z2685 100),(R (R Z7407 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3616⟩,⟨⟨(R u15 Z726 15),(R Z5005 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),Z6079,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2896,(R (R Z7645 u98 98) u104 104),Z2896,Z2896⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5221,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2230,(R (R Z6957 u24 24) u88 88),Z2230,Z2230⟩,Z3202⟩,⟨⟨(R u102 Z293 102),(R Z4730 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1317 90),(R Z5441 u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2532 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3408⟩,⟨⟨(R u79 Z550 79),(R Z4906 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5740,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2750,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2750,Z2750⟩,Z3665⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5050 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6319,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7741 u98 98) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4422,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1069,Z5295,Z1069,Z1069⟩,⟨Z2326,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z346 79),Z4751,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z5483,Z1369,Z1369⟩,⟨(R u49 Z2548 49),(R Z7296 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨(R u79 Z647 79),(R Z4932 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5830 u124 124),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u102 Z2791 102),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5082,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6555 u98 98),Z2083,Z2083⟩,(R u90 Z3009 90),(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4523,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1096,Z5322,Z1096,Z1096⟩,⟨(R u102 Z2379 102),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z415 1),Z4784,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,(R Z5508 u124 124),Z1411,Z1411⟩,⟨(R u113 Z2624 113),(R Z7345 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3557⟩,⟨⟨Z694,(R Z4958 u76 76),Z694,Z694⟩,⟨(R Z1788 u36 36),Z5955,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩,⟨⟨Z943,Z5135,Z943,Z943⟩,⟨(R u44 Z2139 44),(R (R Z6793 u24 24) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3073,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z5145,Z952,Z952⟩,⟨Z2144,(R (R Z6802 u24 24) u88 88),Z2144,Z2144⟩,Z3093⟩,⟨⟨(R u1 Z200 1),Z4532,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5352,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u112 Z2387 112),(R (R Z7191 u82 82) u94 94),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u65 Z440 65),Z4802,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1422 90),(R Z5606 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2636 113),Z7373,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨Z706,(R Z4965 u76 76),Z706,Z706⟩,⟨(R u100 Z1799 100),(R (R Z5974 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),(R (R Z7561 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5193,Z985,Z985⟩,⟨Z2181,(R (R Z6910 u82 82) u104 104),Z2181,Z2181⟩,Z3182⟩,⟨⟨(R Z272 u38 38),(R Z4668 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),Z5402,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2511 49),(R (R Z7231 u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3365⟩,⟨⟨(R u90 Z495 90),Z4856,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1502,(R Z5707 u124 124),Z1502,Z1502⟩,⟨(R u49 Z2705 49),(R Z7440 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3632⟩,⟨⟨(R u15 Z737 15),(R Z5011 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),Z6123,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7677,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z5261,Z1025,Z1025⟩,⟨(R Z2241 u111 111),Z6981,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3220⟩,⟨⟨(R u15 Z315 15),(R Z4736 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5452 u124 124),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨Z567,(R Z4914 u76 76),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5751,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2766,(R (R Z7510 u24 24) u88 88),Z2766,Z2766⟩,Z3690⟩,⟨⟨(R u15 Z763 15),Z5058,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2002,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2002,Z2002⟩,⟨Z2961,(R Z7757 u98 98),Z2961,Z2961⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5301 u124 124),Z1075,Z1075⟩,⟨Z2348,(R Z7108 u98 98),Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z377 u24 24),Z4761,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨(R u113 Z2569 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3510⟩,⟨⟨(R u79 Z659 79),(R Z4939 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5842,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2799 102),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5094,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2110,Z6595,Z2110,Z2110⟩,(R u63 Z3019 63),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4166,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,Z5166,Z965,Z965⟩,⟨(R u44 Z2148 44),(R (R Z6829 u94 94) u98 98),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z221 65),Z4544,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z5362,Z1141,Z1141⟩,⟨(R u102 Z2391 102),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u65 Z449 65),Z4810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z5640,Z1452,Z1452⟩,⟨Z2665,(R (R Z7398 u24 24) u88 88),Z2665,Z2665⟩,Z3594⟩,⟨⟨Z715,(R Z4986 u76 76),Z715,Z715⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R Z6002 u104 104),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨Z2862,(R (R Z7566 u24 24) u88 88),Z2862,Z2862⟩,Z3830⟩⟩,⟨⟨⟨Z35,Z4262,Z35,Z35⟩,⟨(R Z996 u24 24),Z5203,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2187 u98 98),(R Z6935 u94 94),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3195⟩,⟨⟨(R u102 Z283 102),Z4682,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1265 90),Z5411,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2525 113),(R Z7237 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨(R Z507 u76 76),Z4886,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1509,(R Z5730 u124 124),Z1509,Z1509⟩,⟨(R u113 Z2727 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨(R u79 Z742 79),(R (R Z5034 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1958 102),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2927 49),(R (R Z7691 u94 94) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4346,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1051,Z5267,Z1051,Z1051⟩,⟨(R u44 Z2258 44),(R (R Z7043 u82 82) u98 98),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z331 79),(R Z4743 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2541,(R Z7279 u82 82),Z2541,Z2541⟩,Z3460⟩,⟨⟨Z586,(R Z4921 u76 76),Z586,Z586⟩,⟨(R Z1627 u24 24),Z5820,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2778 u38 38),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3703⟩,⟨⟨(R u79 Z787 79),Z5067,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6391 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2977,(R Z7767 u98 98),Z2977,Z2977⟩,Z4002⟩⟩,⟨⟨⟨Z147,Z4486,Z147,Z147⟩,⟨Z1083,(R Z5310 u124 124),Z1083,Z1083⟩,⟨Z2367,(R Z7131 u98 98),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z401 u104 104),Z4771,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3528⟩,⟨⟨Z676,(R Z4945 u76 76),Z676,Z676⟩,⟨(R (R Z1733 u36 36) u38 38),Z5851,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z7535 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3771⟩,⟨⟨(R Z888 u26 26),Z5099,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2125,(R (R Z6734 u24 24) u88 88),Z2125,Z2125⟩,(R u63 Z3030 63),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4182 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5175,Z970,Z970⟩,⟨(R u44 Z2152 44),(R Z6844 u98 98),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z232 65),Z4552,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5370,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3321⟩,⟨⟨Z460,(R Z4836 u124 124),Z460,Z460⟩,⟨Z1471,Z5660,Z1471,Z1471⟩,⟨(R Z2673 u36 36),(R (R Z7403 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3613⟩,⟨⟨(R Z721 u94 94),(R Z4995 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R Z6035 u82 82),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R Z2883 u24 24),(R Z7635 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z5215,Z1016,Z1016⟩,⟨Z2205,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2205,Z2205⟩,Z3199⟩,⟨⟨(R u102 Z288 102),Z4706,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1277,Z5432,Z1277,Z1277⟩,⟨(R u113 Z2529 113),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩,⟨⟨(R u15 Z518 15),Z4893,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R Z5736 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R u79 Z747 79),(R Z5041 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6227 u82 82),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7710 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4362 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,(R Z5290 u124 124),Z1058,Z1058⟩,⟨Z2300,(R (R Z7083 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z341 79),(R Z4748 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1357,Z5463,Z1357,Z1357⟩,⟨(R u49 Z2545 49),(R Z7291 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3489⟩,⟨⟨(R u15 Z634 15),(R Z4929 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z5826 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u102 Z2787 102),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3735⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5077,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2040,(R Z6523 u94 94),Z2040,Z2040⟩,⟨(R Z2991 u26 26),Z7852,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4008⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4510,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1093,Z5316,Z1093,Z1093⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7159,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3264⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4779,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1402,(R Z5501 u124 124),Z1402,Z1402⟩,⟨(R u113 Z2621 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3543⟩,⟨⟨Z691,(R Z4953 u76 76),Z691,Z691⟩,⟨(R Z1737 u38 38),Z5856,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3791⟩,⟨⟨Z934,(R Z5125 u124 124),Z934,Z934⟩,⟨Z2136,(R (R Z6754 u82 82) u98 98),Z2136,Z2136⟩,(R u127 Z3061 127),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z5181 u124 124),Z978,Z978⟩,⟨Z2156,(R Z6891 u98 98),Z2156,Z2156⟩,(R u127 Z3164 127)⟩,⟨⟨Z247,(R Z4644 u124 124),Z247,Z247⟩,⟨(R Z1179 u88 88),Z5396,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3328⟩,⟨⟨(R Z483 u26 26),Z4851,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1495 u94 94),Z5690,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2689 100),(R (R Z7408 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3617⟩,⟨⟨(R u15 Z728 15),(R Z5006 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),Z6095,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2907 u88 88),(R Z7646 u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1020 u82 82),Z5236,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6958 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3203⟩,⟨⟨Z294,(R Z4732 u124 124),Z294,Z294⟩,⟨(R u90 Z1318 90),Z5443,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2533 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨(R u79 Z551 79),(R Z4908 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5741 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2753,(R (R Z7503 u24 24) u88 88),Z2753,Z2753⟩,Z3668⟩,⟨⟨Z758,(R (R Z5054 u76 76) u124 124),Z758,Z758⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6343,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z7747 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,(R Z5296 u124 124),Z1070,Z1070⟩,⟨Z2330,(R (R Z7091 u24 24) u88 88),Z2330,Z2330⟩,(R u63 Z3244 63)⟩,⟨⟨Z353,Z4752,Z353,Z353⟩,⟨Z1375,Z5485,Z1375,Z1375⟩,⟨(R u49 Z2549 49),Z7299,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨(R u79 Z648 79),(R Z4934 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z5831,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2795 102),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5085,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,Z6571,Z2084,Z2084⟩,(R u90 Z3010 90),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4524,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1100 u24 24),(R Z5325 u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u102 Z2382 102),(R (R Z7177 u82 82) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),Z4788,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5600,Z1412,Z1412⟩,⟨(R u113 Z2632 113),(R Z7349 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3559⟩,⟨⟨Z695,(R Z4959 u76 76),Z695,Z695⟩,⟨(R Z1789 u36 36),Z5959,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3797⟩,⟨⟨Z948,(R Z5136 u124 124),Z948,Z948⟩,⟨(R u44 Z2140 44),(R (R Z6794 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u44 Z3074 44),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z953,(R Z5146 u124 124),Z953,Z953⟩,⟨Z2145,(R (R Z6803 u24 24) u88 88),Z2145,Z2145⟩,Z3124⟩,⟨⟨(R u1 Z201 1),Z4534,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5355,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z7195 u82 82) u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z441 65),Z4806,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1431 90),(R Z5630 u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2645,Z7375,Z2645,Z2645⟩,Z3589⟩,⟨⟨Z708,(R Z4980 u76 76),Z708,Z708⟩,⟨(R u100 Z1800 100),Z5994,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),(R (R Z7562 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z5197,Z986,Z986⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z6918 u24 24) u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3183⟩,⟨⟨Z276,Z4670,Z276,Z276⟩,⟨(R Z1260 u26 26),Z5405,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2515 49),(R Z7232 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3376⟩,⟨⟨(R u90 Z502 90),(R Z4857 u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1503,Z5725,Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z7442 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩,⟨⟨(R u15 Z738 15),(R Z5029 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1905 102),Z6135,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,(R (R Z7688 u94 94) u98 98),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4338,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨(R u44 Z2245 44),(R Z6988 u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u15 Z317 15),(R Z4738 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5453,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2538 113),(R (R Z7265 u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3452⟩,⟨⟨(R u44 Z580 44),(R Z4918 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5752 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R (R Z7511 u24 24) u88 88),Z2768,Z2768⟩,Z3691⟩,⟨⟨(R u15 Z764 15),Z5061,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2003,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2003,Z2003⟩,⟨Z2965,(R Z7758 u98 98),Z2965,Z2965⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨Z2354,Z7112,Z2354,Z2354⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z378 u24 24),Z4767,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,Z5491,Z1390,Z1390⟩,⟨(R u113 Z2572 113),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3517⟩,⟨⟨(R u79 Z660 79),(R Z4940 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2801,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2801,Z2801⟩,Z3765⟩,⟨⟨(R Z885 u26 26),Z5095,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2113,Z6623,Z2113,Z2113⟩,(R u63 Z3023 63),(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,Z5167,Z966,Z966⟩,⟨(R u44 Z2149 44),(R Z6835 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z225 65),(R Z4546 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z5365,Z1142,Z1142⟩,⟨(R u102 Z2392 102),(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3317⟩,⟨⟨(R u65 Z450 65),(R Z4811 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,(R Z5650 u124 124),Z1464,Z1464⟩,⟨(R Z2670 u36 36),(R (R Z7399 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3595⟩,⟨⟨(R Z718 u94 94),(R Z4988 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z6007,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨Z2865,(R Z7567 u94 94),Z2865,Z2865⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R Z5206 u124 124),Z1004,Z1004⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z6947 u24 24) u88 88),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3196⟩,⟨⟨Z285,(R Z4688 u124 124),Z285,Z285⟩,⟨(R u90 Z1267 90),(R Z5415 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2526 113),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3393⟩,⟨⟨Z512,(R Z4887 u124 124),Z512,Z512⟩,⟨Z1510,Z5731,Z1510,Z1510⟩,⟨(R u113 Z2731 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨(R u79 Z743 79),(R Z5035 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1959 102),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),(R (R Z7695 u94 94) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1052,Z5285,Z1052,Z1052⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z7049 u82 82),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u79 Z334 79),(R Z4744 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R u49 Z2542 49),(R Z7282 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨Z618,(R Z4924 u76 76),Z618,Z618⟩,⟨(R Z1628 u24 24),Z5822,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2779 u38 38),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3726⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5070,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6395 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2987 u26 26),(R Z7768 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4005⟩⟩,⟨⟨⟨Z158,Z4494,Z158,Z158⟩,⟨Z1084,Z5311,Z1084,Z1084⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7133 u98 98),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4773,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1399,Z5496,Z1399,Z1399⟩,⟨(R u49 Z2609 49),(R (R Z7316 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩,⟨⟨Z688,(R Z4949 u76 76),Z688,Z688⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5852 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7536 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R Z889 u26 26),(R Z5100 u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2133,(R Z6738 u98 98),Z2133,Z2133⟩,(R u63 Z3035 63),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4184 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R Z5176 u124 124),Z972,Z972⟩,⟨Z2153,(R Z6847 u98 98),Z2153,Z2153⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z237 65),Z4622,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,(R Z5371 u124 124),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨Z470,Z4838,Z470,Z470⟩,⟨Z1490,(R Z5661 u124 124),Z1490,Z1490⟩,⟨(R u100 Z2679 100),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3614⟩,⟨⟨(R Z722 u94 94),(R Z5001 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R (R Z6046 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2884 u24 24),(R Z7637 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5216,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2209,(R (R Z6955 u24 24) u88 88),Z2209,Z2209⟩,Z3200⟩,⟨⟨(R u102 Z289 102),(R Z4724 u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1280,Z5436,Z1280,Z1280⟩,⟨(R u113 Z2530 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R u15 Z519 15),(R Z4904 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1520,Z5737,Z1520,Z1520⟩,⟨(R u113 Z2744 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),(R Z5042 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R Z6238 u24 24) u88 88),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7716 u94 94) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4363 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,Z5292,Z1063,Z1063⟩,⟨Z2318,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2318,Z2318⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4749 u76 76) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z5481,Z1364,Z1364⟩,⟨(R u49 Z2546 49),(R Z7292 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3491⟩,⟨⟨(R u79 Z645 79),(R Z4930 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5827,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2788,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2788,Z2788⟩,Z3737⟩,⟨⟨Z811,Z5080,Z811,Z811⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6527 u94 94),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u90 Z2998 90),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4521,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1094,Z5319,Z1094,Z1094⟩,⟨(R u112 Z2377 112),Z7162,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z406,(R Z4782 u124 124),Z406,Z406⟩,⟨Z1403,(R Z5506 u124 124),Z1403,Z1403⟩,⟨(R u113 Z2622 113),Z7324,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3553⟩,⟨⟨Z692,(R Z4954 u76 76),Z692,Z692⟩,⟨Z1765,(R Z5862 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3792⟩,⟨⟨Z935,Z5127,Z935,Z935⟩,⟨(R u44 Z2137 44),(R (R Z6765 u24 24) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3062 127),(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z5182,Z979,Z979⟩,⟨Z2168,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2168,Z2168⟩,(R u127 Z3165 127)⟩,⟨⟨Z261,Z4646,Z261,Z261⟩,⟨(R Z1180 u88 88),Z5398,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3352⟩,⟨⟨(R Z484 u26 26),Z4852,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1496 u94 94),(R Z5691 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2692 100),(R (R Z7409 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3618⟩,⟨⟨(R u15 Z730 15),(R Z5007 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),Z6107,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7648 u98 98),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1021 u88 88),(R Z5245 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6960 u94 94),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3208⟩,⟨⟨(R u15 Z308 15),(R Z4733 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),Z5446,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2534 113),(R (R Z7253 u82 82) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨(R u79 Z555 79),(R Z4909 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5742,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,(R (R Z7504 u24 24) u88 88),Z2755,Z2755⟩,Z3680⟩,⟨⟨(R u15 Z759 15),(R Z5055 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R Z6354 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R (R Z7748 u98 98) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,Z5297,Z1071,Z1071⟩,⟨(R Z2344 u111 111),(R (R Z7092 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3247 63)⟩,⟨⟨Z357,Z4753,Z357,Z357⟩,⟨Z1376,(R Z5486 u124 124),Z1376,Z1376⟩,⟨(R u49 Z2550 49),Z7305,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩,⟨⟨(R u79 Z656 79),(R (R Z4935 u76 76) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5837 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2796 102),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5086 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,Z6579,Z2104,Z2104⟩,(R u90 Z3011 90),(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4526,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1112,Z5326,Z1112,Z1112⟩,⟨(R u102 Z2383 102),(R Z7180 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z429,Z4792,Z429,Z429⟩,⟨Z1413,Z5601,Z1413,Z1413⟩,⟨(R u113 Z2633 113),(R Z7351 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨Z696,(R Z4961 u76 76),Z696,Z696⟩,⟨(R u100 Z1796 100),(R Z5962 u82 82),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2846 127),(R (R Z7553 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩,⟨⟨Z949,Z5137,Z949,Z949⟩,⟨Z2141,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2141,Z2141⟩,(R u44 Z3085 44),Z4126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21463 ok21463)
