import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s23872 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837759150552727568) (lf 90117) (lf 90117)) (node (lf 7046897673) (lf 8855355975473992138780) (lf 7046897673) (lf 7046897673)) (node (lf 63227757748243) (lf 882810541734133802) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023607) (lf 15570108452) (lf 2023607) (lf 2023607))) (node (node (lf 11476885643) (lf 1080962877555081268) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 918833285667848244) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718556701) (lf 15839256684) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 8707746006181656166450) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 138546787188771) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 8855355995265201438784) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 747674506507747340) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 120959567364166) (lf 3260709) (lf 3260709))) (node (node (lf 270351) (lf 7084387473004291375120) (lf 270351) (lf 270351)) (node (lf 1477220814650114056) (lf 1004410478170505224) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211047) (lf 491540) (lf 7584211047) (lf 7584211047)) (lf 3293523))) (node (node (node (lf 1597579) (lf 810737553593761820) (lf 1597579) (lf 1597579)) (node (lf 1941645) (lf 9297969756748374245422) (lf 1941645) (lf 1941645)) (node (lf 64327672045637) (lf 122607895019576) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248886969) (lf 8707628905994274553894) (lf 17248886969) (lf 17248886969))) (node (node (lf 9731940485) (lf 864793393975787578) (lf 9731940485) (lf 9731940485)) (node (lf 134152768102578) (lf 1080962874132398132) (lf 134152768102578) (lf 134152768102578)) (node (lf 778327) (lf 9126969352) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7748524324844804292664) (lf 2023647) (lf 2023647))) (node (node (lf 1499287) (lf 981897979403911246) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 8855419045659984740416) (lf 1564859) (lf 1564859)) (node (lf 7047274569) (lf 801717703512834060) (lf 7047274569) (lf 7047274569)) (node (lf 3309875) (lf 129757136912476) (lf 3309875) (lf 3309875))) (node (node (lf 1564823) (lf 918813494458548240) (lf 1564823) (lf 1564823)) (node (lf 8634058124478226456770) (lf 1004410478438940684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 14093533204) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 107212853477404) (lf 13221568645) (lf 13221568645)) (node (lf 1433745) (lf 927837187193028654) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 1004411581708681284) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 990883183661121574) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892722831) (lf 107215269199936) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 7527136375461634375738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 7305658325498614562824) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 13556596796) (lf 3187075) (lf 3187075))) (node (node (lf 6107127827) (lf 13087014998) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 138546787385416) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091)) (lf 3440961)) (node (node (lf 303139) (lf 8043591149838238384156) (lf 303139) (lf 303139)) (node (lf 12249124504285601103884) (lf 1564692) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 11140382756) (lf 7718199347) (lf 7718199347)) (lf 3285391))) (node (node (node (lf 1140924421) (lf 95668451065902) (lf 1140924421) (lf 1140924421)) (node (lf 102816485367955) (lf 864790089333997620) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 1004418178912763974) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8560280133385698639910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956873) (lf 1080969471201902627) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 6862891436130552741904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026932878448541828) (lf 1080983764853276756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314358860) (lf 882796790993436692) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539273)) (node (node (lf 127005875364007) (lf 864776895999770652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 516132) (lf 1695823) (lf 1695823)) (node (lf 13724904574675183108148) (lf 1062950674377408548) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 85768350105628) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 1044940128319766570) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023669) (lf 1044956066809085988) (lf 2023669) (lf 2023669))) (node (node (lf 15944059559947) (lf 878307492667850806) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524332597) (lf 9298077846437966217268) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103053766861) (lf 16375513183) (lf 139103053766861) (lf 139103053766861)) (node (lf 974959) (lf 120958225186866) (lf 974959) (lf 974959))) (node (node (lf 46732801187861) (lf 927853686511222860) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860061) (lf 8043708263219759530048) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 1062926485121302540) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8117513257211776352326) (lf 3162411) (lf 3162411))) (node (node (lf 188431) (lf 7527136352371890192400) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 12818907144) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927727) (lf 909834881834975252) (lf 7449927727) (lf 7449927727)) (lf 3359067))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 7527136368864564609070) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003847) (lf 12819300408) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 7453286337776762372134) (lf 2056315) (lf 2056315))) (node (node (lf 10537246853) (lf 918836589504331834) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 7527136373262611120182) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922204) (lf 1098953083653881864) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067569) (lf 127555697705016) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237129) (lf 1080977171206242382) (lf 1237129) (lf 1237129)) (node (lf 70922862567457) (lf 9298239982621621616704) (lf 70922862567457) (lf 70922862567457)) (node (lf 13282160193960349040712) (lf 1098955282677465100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 134156257230956) (lf 3424567) (lf 3424567))) (node (node (lf 2214830097) (lf 6641611578635998052380) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1044940126306500620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 16375513108) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 7084369478396991160372) (lf 1974465) (lf 1974465)) (node (lf 121510733373595) (lf 13154115652) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 107763280150566) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 927848738507571264) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 8855301948771138011194) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 9002758780282980319240) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 14764703804) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 119859854442586) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 981896874993287244) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 8707854071681992327180) (lf 16846250187) (lf 16846250187)) (lf 3547567)) (node (node (lf 1368227) (lf 7527091322972686172188) (lf 1368227) (lf 1368227)) (node (lf 130306960629963) (lf 127556167467028) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662515) (lf 93462515236900) (lf 16443662515) (lf 16443662515)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 1080959579020197934) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273753084066) (lf 864790090944610356) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398294557) (lf 13556768842) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 107763548586026) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 927847081589669952) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 9002893888271801679880) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 120959433146436) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 702640713149677584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 1135039055815114836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726093) (lf 1062940778772611092) (lf 15906726093) (lf 15906726093)) (lf 3293515)) (node (node (lf 1035923583015338118) (lf 8855301932278463594524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 122609640030244) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662517) (lf 120952453562404) (lf 16443662517) (lf 16443662517)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 107212048072720) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 9298140883638609985564) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 891817741525762098) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023609) (lf 6567806593440074252326) (lf 2023609) (lf 2023609))) (node (node (lf 9887580933094851559428) (lf 927848737836482614) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661720085) (lf 98961818550324) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553297944780) (lf 1099000918718709842) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105583) (lf 12348522552) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645083369476) (lf 112163272966220) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570810909) (lf 981890277923520576) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 1062926485121433612) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 129755928952906) (lf 3326251) (lf 3326251))) (node (node (lf 1319055) (lf 8043645186436697161744) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 1004418174752014344) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 1044942872669356052) (lf 16175194319) (lf 16175194319)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 918823944650850332) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 864786792409727022) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 1098983324787834936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 828753594928267302) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 981886984287633466) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 918834384642572342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 9127100424) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8657969217) (lf 9002956965054864048184) (lf 8657969217) (lf 8657969217))) (node (node (lf 1515681) (lf 119859854393428) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705601568) (lf 1080976068271767624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 9003074085033454960744) (lf 3440955) (lf 3440955))) (node (node (lf 6509830161) (lf 6715425576528734748700) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 122606686879764) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177961) (lf 1044956066809085972) (lf 16175177961) (lf 16175177961)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 837765199141748782) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 819754094670823476) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 990899682979577924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 108862791794726) (lf 2072701) (lf 2072701))) (node (node (lf 9346855575561) (lf 105564055715904) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1135009369000837178) (lf 12416639157) (lf 12416639157)) (node (lf 1990891) (lf 97865662087176) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 1098993765584617532) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 1135026965952036954) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 112156629188684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 97859890610196) (lf 1941613) (lf 1941613)) (lf 3293509)) (node (node (lf 10773348927598900822020) (lf 7527109337371195686940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 122606686879780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 97860561813540) (lf 16846315699) (lf 16846315699)) (lf 3277173))) (node (node (node (lf 5033271307) (lf 837768497676632116) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 927840484519903284) (lf 1482805) (lf 1482805)) (node (lf 53332555767885) (lf 14094426194) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104664527069) (lf 127554758180906) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422740499) (lf 112163272884296) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109995) (lf 105559559307328) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 127552476479496) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 8117513256112264724548) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 783705505637187600) (lf 121506840682637) (lf 121506840682637)) (node (lf 113263053914246) (lf 122604673597448) (lf 113263053914246) (lf 113263053914246)) (node (lf 16980517101) (lf 11945787412) (lf 16980517101) (lf 16980517101)) (lf 3408207)) (node (node (lf 2617548809) (lf 85768350007324) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998050958) (lf 1004400584578973734) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 13153894436) (lf 16443547829) (lf 16443547829)) (lf 10939531331)))) (node (node (node (node (lf 1335431) (lf 107212048171024) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 7084360467899201519662) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 14966734898) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007273) (lf 93469628776486) (lf 2007273) (lf 2007273))) (node (node (lf 9887797112474236461060) (lf 107214598307894) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93091568025198314593337380) (lf 1135006070466052148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763637916) (lf 74769206771720) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 7748515317645549535288) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 1080976071694614604) (lf 5838659603) (lf 5838659603)) (node (lf 516155) (lf 105559559422016) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 7453232280287582666764) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 120960372670546) (lf 3522863) (lf 3522863))) (node (node (lf 1269903) (lf 918813493921644560) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 860280996711710732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 945864778902454292) (lf 16040911055) (lf 16040911055)) (lf 3277149))) (node (node (node (lf 2483200005) (lf 107212853379100) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 95663149350958) (lf 11745419407) (lf 11745419407)) (node (lf 104575551798932480008470554) (lf 1826876) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255266875) (lf 8117396146029278461990) (lf 8255266875) (lf 8255266875))) (node (node (lf 5301739535) (lf 1135009371618508858) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 918834385179476022) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 6567788562548890320904) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 13153894460) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378259) (lf 13087014996) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231119008) (lf 138546787287112) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266891) (lf 8117477196528920117260) (lf 8255266891) (lf 8255266891)) (lf 3277117)) (node (node (lf 12953329821) (lf 7527082315773431414812) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468997) (lf 107764957872148) (lf 59929625468997) (lf 59929625468997)) (node (lf 1990771) (lf 801731996492808228) (lf 1990771) (lf 1990771)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 918829992434565166) (lf 13355901063) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 837768492375031860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956382669815962) (lf 1098986074036666436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 127554489745446) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1224988445433233416) (lf 981890277923381312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953526453) (lf 9298077849736501100602) (lf 12953526453) (lf 12953526453)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 108864805060676) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 138551552344160) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358017388738) (lf 113256140800078) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429788193594314408036) (lf 115454224138260) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511)) (node (node (lf 6912598055) (lf 9297996768450533867548) (lf 6912598055) (lf 6912598055)) (node (lf 1062962225558880396) (lf 107764957872164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329300565) (lf 1098976173398310948) (lf 68727329300565) (lf 68727329300565)) (lf 3449251))) (node (node (node (lf 11476770955) (lf 918833290969448500) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 98962489540660) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555702301) (lf 14967079004) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 9002839868166017318962) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013723795) (lf 119859854393416) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 918839882737614912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 9002956938666584981512) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8707854102468317904964) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084556) (lf 7527082309176361648144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259987013) (lf 860288693024784392) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484301) (lf 12348489748) (lf 16980484301) (lf 16980484301)) (lf 3539279)) (node (node (lf 7046750217) (lf 918820091528314908) (lf 7046750217) (lf 7046750217)) (node (lf 50033618231379) (lf 12819152934) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 1098987168514752548) (lf 7986798647) (lf 7986798647)) (lf 878297594512916496))))) (node (node (node (node (node (lf 155653) (lf 864770297587589136) (lf 155653) (lf 155653)) (node (lf 1333122668064718856) (lf 9298077833243826683932) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 102158438020456222141603906) (lf 1004410480452206634) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 15838576676) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 1135006073083625524) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 8043699249423435006004) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718491165) (lf 15838576735) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 111062620389426) (lf 1056879) (lf 1056879))) (node (node (lf 29139004465171) (lf 138549404860488) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311931) (lf 9298077853035035983936) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 882782497342128140) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 127556637229126) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 7527109330774125920272) (lf 778273) (lf 778273)) (node (lf 1477237857281687560) (lf 891817738707189768) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211023) (lf 120952453562388) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 15839084684) (lf 819750795330633774) (lf 15839084684) (lf 15839084684)) (node (lf 51132995510293) (lf 882810542673657912) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105529) (lf 9002776811174164250662) (lf 2105529) (lf 2105529))) (node (node (lf 10537279629) (lf 878307492936286266) (lf 10537279629) (lf 10537279629)) (node (lf 16376045746) (lf 1135006070466150452) (lf 16376045746) (lf 16376045746)) (node (lf 778319) (lf 945830694041583624) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 111063023042616) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 981897981551394894) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 9298140903429819285568) (lf 1564855) (lf 1564855)) (node (lf 7584161893) (lf 7231925394598193938444) (lf 7584161893) (lf 7584161893)) (node (lf 3424565) (lf 134155183489116) (lf 3424565) (lf 3424565))) (node (node (lf 1826967) (lf 79171280338960) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 9396019212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792662171752) (lf 14764703764) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 1080953531236483100) (lf 13221601413) (lf 13221601413)) (node (lf 1974447) (lf 95663954755630) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 909834889686761540) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 1044926379994873894) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 918839888039215168) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 864793388674187322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 990902974870536252) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 131954482479190) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1135039055815114824) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059)) (lf 3473729)) (node (node (lf 319523) (lf 810733701276532764) (lf 319523) (lf 319523)) (node (lf 121509793849541) (lf 778260) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 990883183660941348) (lf 16577896691) (lf 16577896691)) (lf 3375473))) (node (node (node (lf 4899086345) (lf 981880387217866798) (lf 4899086345) (lf 4899086345)) (node (lf 133603213615283) (lf 7527136372163099492404) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555816989) (lf 1044943978019749958) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 8707854085975643488294) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731940489) (lf 1080969474624847936) (lf 9731940489) (lf 9731940489)) (node (lf 33539064487979) (lf 1135009369001033786) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8707773037675025088580) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569869) (lf 7084252365015470014480) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 1135026961187029076) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 11140382740) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 127005338427527) (lf 864776896133988380) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 1564708) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676543674628493180980) (lf 1098979471933243428) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 107212047974416) (lf 1106053) (lf 1106053)) (node (lf 10994520702000933650442) (lf 1080949679992766492) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133055538421954) (lf 1098983323848310826) (lf 133055538421954) (lf 133055538421954)) (node (lf 16577896633) (lf 1062977062656868388) (lf 16577896633) (lf 16577896633))) (node (node (lf 42333143932939) (lf 107214598111286) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638464533) (lf 927840484922605620) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733389981) (lf 16376389748) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 127555295051826) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 112161125466188) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 927847082797678656) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 747674506507878412) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 9003002008747719229510) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 7600923328666862616592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829174317131) (lf 9127583752) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 13153894420) (lf 7449731119) (lf 7449731119)) (lf 3391835))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 872488965) (lf 872488965)) (node (lf 11142112669538808283150) (lf 864786791604420654) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248672326) (lf 14966784056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615731) (lf 97867675353126) (lf 8389615731) (lf 8389615731))) (node (node (lf 112710479093893) (lf 927843788759089210) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796951) (lf 864791189650931766) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585320401457348640) (lf 747672307484622856) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067553) (lf 129754720993336) (lf 8658067553) (lf 8658067553))) (node (node (lf 1515671) (lf 1080977173353726030) (lf 1515671) (lf 1515671)) (node (lf 11806208975238779568160) (lf 112155823800392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 7453367388276404027404) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 8560280157574954451026) (lf 3506487) (lf 3506487))) (node (node (lf 4362346525) (lf 7084333436405832597532) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 1062972117002059788) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 990907372917112852) (lf 132507192107241) (lf 132507192107241)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 810743601377476654) (lf 9597689991) (lf 9597689991)) (node (lf 1974417) (lf 819754093060210740) (lf 1974417) (lf 1974417)) (node (lf 138003542139035) (lf 14966882372) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 7748515307749944885286) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 105564055699520) (lf 13892968591) (lf 13892968591)) (node (lf 3825655861) (lf 9298023806540972556346) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 765686707470549000) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 15570108476) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1080983768276009050) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 112156629172300) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155)) (lf 3178821)) (node (node (lf 1400995) (lf 819740899725983772) (lf 1400995) (lf 1400995)) (node (lf 121509793849485) (lf 129755190755348) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 11408850980) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 1138699) (lf 1080971124630487086) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 8855301945472603127860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 14966931530) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 108863060230186) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1543675923) (lf 1135012667535679552) (lf 1543675923) (lf 1543675923)) (node (lf 94902964506261946789871642) (lf 105558754000960) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 108860778528776) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663780156267462668) (lf 8855139796094808195088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768159698950) (lf 1135026961187078234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 1098969576328445972) (lf 139104396091621) (lf 139104396091621)) (lf 3342667)) (node (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 127556167467044) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576181) (lf 127550328635428) (lf 139104664576181) (lf 139104664576181)) (lf 102265520676922)))) (node (node (node (node (lf 1597573) (lf 981874338628845584) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 1134992876326617116) (lf 12550791339) (lf 12550791339)) (node (lf 1089990970752647314) (lf 1004411580500721714) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248985321) (lf 765703200144965670) (lf 17248985321) (lf 17248985321))) (node (node (lf 9887797105876965343236) (lf 107214598225974) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299813) (lf 981883680853753908) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510666272924) (lf 1099005865245966440) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105567) (lf 1044936275599523896) (lf 2105567) (lf 2105567))) (node (node (lf 83418980840616371454885892) (lf 981896882039767116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11658900736126696767540) (lf 105559559405632) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040911015) (lf 6272640659568023879692) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 134153975529546) (lf 3359023) (lf 3359023))) (node (node (lf 1564833) (lf 864770299735310352) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 1044940126038065160) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 1062957271447273492) (lf 16175194287) (lf 16175194287)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 918841536836894748) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 8855301942174068244526) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 107764957872188) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 7231952430489609371686) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973579) (lf 102265520914490) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 100061195862070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 990866690986508296) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 8560280143281303289912) (lf 8657838145) (lf 8657838145))) (node (node (lf 1515657) (lf 6443139107) (lf 1515657) (lf 1515657)) (node (lf 11806492703664705568800) (lf 1135019264605519944) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255283307) (lf 9002893890470824935436) (lf 8255283307) (lf 8255283307)) (lf 3506491)) (node (node (lf 6510092321) (lf 6862999529118679597084) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 105014769303572) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952557) (lf 1098999263142838292) (lf 17248952557) (lf 17248952557)) (lf 3342691))) (node (node (node (lf 11208351879) (lf 864786796906020910) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 7084387492795500675124) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 1044942878508122180) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 8560181054193896308774) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143082815497) (lf 107215269314624) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416639157) (lf 918836584202731578) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 7748434226463977652232) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 1044956066809086012) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 131952334995552) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 981896875395989580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930667) (lf 107756703219732) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 1368103) (lf 837755298235498524) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 105015306240036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16309182643) (lf 909824986230177828) (lf 16309182643) (lf 16309182643)) (lf 3309941))) (node (node (node (lf 5033517067) (lf 864790095440904244) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 98961684234292) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057749) (lf 14093639762) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 8117513241818613563434) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570224147) (lf 113262784528456) (lf 5570224147) (lf 5570224147)) (node (lf 138001260109979) (lf 1080969471201968192) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8560235113882099269700) (lf 3522845) (lf 3522845))) (node (node (lf 87971467575436) (lf 6862999522521609830416) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035941177349128326) (lf 1004393985495842824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 945853783786012692) (lf 16175177933) (lf 16175177933)) (lf 3440975)) (node (node (lf 7046750245) (lf 1080949679992668188) (lf 7046750245) (lf 7046750245)) (node (lf 1071978770998018190) (lf 1004403883113906214) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664461493) (lf 945863679390810148) (lf 139104664461493) (lf 139104664461493)) (lf 734172510832263184)))) (node (node (node (node (lf 1597575) (lf 1080953530431176720) (lf 1597575) (lf 1597575)) (node (lf 1400973) (lf 7527082325669036064814) (lf 1400973) (lf 1400973)) (node (lf 64327135158341) (lf 1004418177570586674) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443580601) (lf 7748398214159633039398) (lf 16443580601) (lf 16443580601))) (node (node (lf 9731940491) (lf 1080963977066709046) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025198314593222676) (lf 1135006070466068532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138553297830044) (lf 828737101985120264) (lf 138553297830044) (lf 138553297830044)) (node (lf 2056415) (lf 8560172056890246201400) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 1135019267223158860) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 1080969471202082880) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 127557442535506) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 79170474934288) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 860285394758287372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 990900775847247892) (lf 16040911023) (lf 16040911023)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 89620667351068) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1080959575597318190) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961242) (lf 127556167467068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 882796790993616934) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154239495) (lf 105557948629027) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 100062001266742) (lf 135802102669479) (lf 135802102669479)) (node (lf 942115) (lf 6789149491433807593480) (lf 942115) (lf 942115)) (node (lf 2105585) (lf 990899676335603772) (lf 2105585) (lf 2105585))) (node (node (lf 1946378251) (lf 131954482479188) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 138546787303496) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (lf 3350935)) (node (node (lf 1319057) (lf 7600869292068403839004) (lf 1319057) (lf 1319057)) (node (lf 51132458639373) (lf 108864469516308) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986913395) (lf 91263491948580) (lf 7986913395) (lf 7986913395)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 927848737299611694) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 837768493180338228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 129753513033766) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1224996691971784716) (lf 981891934036115520) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12953526453) (lf 102261024522298) (lf 12953526453) (lf 12953526453)) (node (lf 8929278100447367282850) (lf 9002839845076273135624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7748524331441874059332) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477269) (lf 1135039058432458864) (lf 33537319477269) (lf 33537319477269)) (node (lf 112163408068740) (lf 119852807929940) (lf 112163408068740) (lf 112163408068740)) (node (lf 13429734148749317144652) (lf 127550328438804) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375433)) (node (node (lf 30239724199943) (lf 864776895194464284) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472097464460) (lf 122608700391460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329300533) (lf 101159096746020) (lf 68727329300533) (lf 68727329300533)) (lf 3187075))) (node (node (node (lf 13624254603) (lf 927840490224205876) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 1080962874132201524) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 15570821224) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 11945869362) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161207443) (lf 10939531336) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 918839882871832640) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676933) (lf 8560280116893024223240) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9003002007648207601732) (lf 3178789) (lf 3178789))) (node (node (lf 120956816408716) (lf 810727103401459728) (lf 120956816408716) (lf 120956816408716)) (node (lf 40136939708425) (lf 105012487749640) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 945857082320945172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162451)) (node (node (lf 3825508361) (lf 918820091662532636) (lf 3825508361) (lf 3825508361)) (node (lf 47834460741651) (lf 14966636582) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 13556596772) (lf 7986667575) (lf 7986667575)) (lf 810737552788455440))))) (node (node (node (node (node (lf 286725) (lf 864780748316999696) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 85767679016988) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 12819185706) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 16375513124) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 918833286473154612) (lf 33538930286629) (lf 33538930286629)) (node (lf 105181121531399715726983244) (lf 15839518828) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007735) (lf 8560199075189475590194) (lf 1007735) (lf 1007735))) (node (node (lf 46731190509587) (lf 138546787188803) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064504349) (lf 927847081992372288) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798663) (lf 909804095509004300) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 129755660517446) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 1477237857281671176) (lf 1004411577682149384) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584210991) (lf 134148203708436) (lf 7584210991) (lf 7584210991)) (lf 3408215))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 837765193840148526) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 1004410481391730744) (lf 64327672045589) (lf 64327672045589)) (node (lf 1908921) (lf 801731997163995174) (lf 1908921) (lf 1908921))) (node (node (lf 112710479126669) (lf 102265520717882) (lf 112710479126669) (lf 112710479126669)) (node (lf 16376070325) (lf 9298239976024551850036) (lf 16376070325) (lf 16376070325)) (node (lf 1827035) (lf 990866690986377224) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 115461069619256) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 113260637192270) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 1080969471202164800) (lf 1564847) (lf 1564847)) (node (lf 7047258185) (lf 101164465455116) (lf 7047258185) (lf 7047258185)) (node (lf 3359031) (lf 129757942218856) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1080943082922999824) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 14966423564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723052) (lf 15570108436) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490145))) (node (node (node (lf 107761535877253) (lf 1080971123422527516) (lf 107761535877253) (lf 107761535877253)) (node (lf 16174669969) (lf 1135002771931168814) (lf 16174669969) (lf 16174669969)) (node (lf 121510733439131) (lf 1004413780731969604) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 1062940778772791334) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 918841539252813888) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 864793388808405050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 8117315064743311228936) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1062960569982206012) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 138549404860502) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 927853679062138956) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819)) (lf 3506497)) (node (node (lf 352291) (lf 8855247889082935050268) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 1826836) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846332147) (lf 1062940778772611108) (lf 16846332147) (lf 16846332147)) (lf 3408241))) (node (node (node (lf 9731907719) (lf 95668451147822) (lf 9731907719) (lf 9731907719)) (node (lf 133603213598867) (lf 7600923348458071916596) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294605) (lf 1098987173548294214) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245805) (lf 101166478721066) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805715085) (lf 1080971125838446656) (lf 10805715085) (lf 10805715085)) (node (lf 33539064422427) (lf 9298239979323086733370) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 7748515291257270468616) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 9002920942854914785348) (lf 3178773) (lf 3178773))) (node (node (lf 85835946946058649289785356) (lf 7526974222785304559632) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 131948912312404) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 945847186716147732) (lf 16175177963) (lf 16175177963)) (lf 3244363)) (node (node (lf 819750800901554310) (lf 8043645193033766928412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339913230) (lf 778276) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101521842143284) (lf 107756703416356) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 918823943845543952) (lf 1138821) (lf 1138821)) (node (lf 10994736881380318601250) (lf 1134992876326518812) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119860928987282) (lf 882810542271004722) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023657) (lf 1099005860212703268) (lf 2023657) (lf 2023657))) (node (node (lf 15944059559941) (lf 918834390481076278) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864357) (lf 8043708256622689763380) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103053766813) (lf 1044950575089516626) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 134152364916786) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046450943836164) (lf 112163272949836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311925) (lf 8855365002464456196160) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 76969840771084) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 120959835799626) (lf 3260715) (lf 3260715))) (node (node (lf 1319067) (lf 864770298930003984) (lf 1319067) (lf 1319067)) (node (lf 58829979623499) (lf 14966390792) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 945863679390810132) (lf 16175194347) (lf 16175194347)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 89620667236380) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 864786791738638382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12617996332616565440534) (lf 1004418177973239864) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615723) (lf 8117369124431514189862) (lf 8389615723) (lf 8389615723))) (node (node (lf 13758603405) (lf 107214866645050) (lf 13758603405) (lf 13758603405)) (node (lf 65424767508531) (lf 864791190456238134) (lf 65424767508531) (lf 65424767508531)) (node (lf 12987084341976450695200) (lf 828737101985251336) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 134152767569976) (lf 8658067521) (lf 8658067521))) (node (node (lf 12416458889) (lf 1135020366734786638) (lf 12416458889) (lf 12416458889)) (node (lf 11806492703664705601592) (lf 981896874993221704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145189) (lf 107761535320076) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 9003002015344788996178) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 7527055294175667142684) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 1098983321835044876) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194349) (lf 1044950569250865172) (lf 16175194349) (lf 16175194349)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 819750800632234030) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 7527091336166825705524) (lf 16174817425) (lf 16174817425)) (node (lf 120410684874907) (lf 945863686705791044) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8560172046994641551398) (lf 16846119099) (lf 16846119099))) (node (node (lf 7600842263877932630150) (lf 107215269298240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 102261024423994) (lf 4362543159) (lf 4362543159)) (node (lf 1892547) (lf 93467615510536) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 15838576700) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 1080983770423492698) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1080976068271833164) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 9003074034455920082956) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 130306960629957) (lf 134153237331988) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1044928579017981988) (lf 16577880243) (lf 16577880243)) (lf 3506545))) (node (node (node (lf 1812045835) (lf 1135002774548742190) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 9298023803242437673012) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 1044946177043005514) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 115460130095146) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 105558888218688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 115457848393736) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 129755526299716) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736230924) (lf 9297861653864642740240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486173319) (lf 105012487421960) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177957) (lf 11408850964) (lf 16175177957) (lf 16175177957)) (lf 3391821)) (node (node (lf 8486322024707295297670) (lf 918820090991411228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 134153237332004) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980549861) (lf 129749620326436) (lf 16980549861) (lf 16980549861)) (lf 107215269134371)))) (node (node (node (node (lf 1138823) (lf 981891930814890000) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 9298239962830412316700) (lf 15772016811) (lf 15772016811)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105589) (lf 7231889380094826070054) (lf 2105589) (lf 2105589))) (node (node (lf 9887797112474236461066) (lf 981884785264377910) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325524299797) (lf 98962489638964) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553297944732) (lf 630578715964833800) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 1098979471933276216) (lf 2105535) (lf 2105535))) (node (node (lf 10182981059645553156100) (lf 112161125564492) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11658900734477227950108) (lf 1080969471202066496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781959) (lf 6567788564747913576460) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 8707854105766852788298) (lf 3440943) (lf 3440943))) (node (node (lf 1826977) (lf 8855301925681393827856) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 1098983321566609416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 1098986069003108372) (lf 16040943823) (lf 16040943823)) (lf 3178845))) (node (node (node (lf 2483134469) (lf 927831143905607708) (lf 2483134469) (lf 2483134469)) (node (lf 11745452175) (lf 9298023799943902789678) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 1564732) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 7305739406784581795878) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973575) (lf 1080966176089964602) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 100062001168438) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 1044909887320260616) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 9003056044246666379320) (lf 2105597) (lf 2105597))) (node (node (lf 101165808402568) (lf 10939531348) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526433) (lf 1135020364117164104) (lf 12953526433) (lf 12953526433)) (node (lf 7315742795) (lf 108861046964236) (lf 7315742795) (lf 7315742795)) (lf 3522875)) (node (node (lf 1319069) (lf 7084360458003596869660) (lf 1319069) (lf 1319069)) (node (lf 51132458688525) (lf 105015306240020) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 1099005860212703252) (lf 17248952553) (lf 17248952553)) (lf 3539303))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 837768491569725492) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 1062957277017636932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 8707773021182350671910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035172900632860393480) (lf 981890277923356707) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953526455) (lf 918836585008037946) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 8117369107938839773192) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1098999263142838332) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 131954482479200) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 9298140910026889052236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930661) (lf 108856349065236) (lf 68727060930661) (lf 68727060930661)) (lf 3162439)) (node (node (lf 3691372583) (lf 837755299040804892) (lf 3691372583) (lf 3691372583)) (node (lf 1062970472097464516) (lf 105015708942372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 11945787428) (lf 2007157) (lf 2007157)) (lf 3342709))) (node (node (node (lf 9597722763) (lf 878307492533633076) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 98961818452020) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767837) (lf 14966997074) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975724) (lf 828760191998033970) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5570256915) (lf 13086916680) (lf 5570256915) (lf 5570256915)) (node (lf 855786745484361882) (lf 1135012667535720512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 134149546344456) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 7084360451406527102992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 126457193447558) (lf 860280996443275272) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484325) (lf 1098976173398310932) (lf 16980484325) (lf 16980484325)) (lf 3457359)) (node (node (lf 3825524745) (lf 1134992876326420508) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 1004410480183771174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 1098986069003108388) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 878287698908119056)))) (node (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 1941675) (lf 810743596075876398) (lf 1941675) (lf 1941675)) (node (lf 46734814781461) (lf 1044940128856637490) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007225) (lf 8117333095634495160358) (lf 2007225) (lf 2007225))) (node (node (lf 10537246859) (lf 1080971125167358006) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 981883681256456244) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 74770817384456) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 9002893914660080746552) (lf 2056383) (lf 2056383))) (node (node (lf 1237139) (lf 113262784577614) (lf 1237139) (lf 1237139)) (node (lf 516143) (lf 1135012667535835200) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 765688906493804556) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 134154512400466) (lf 3227955) (lf 3227955))) (node (node (lf 1826971) (lf 1080943082922901520) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 860288693293219852) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 13556596756) (lf 16040714415) (lf 16040714415)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 981874339434151964) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1135002771931070510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 134153237332028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 909818389160493094) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 105564055601216) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1080963973643927606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 747672308961034248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 1098986069003108412) (lf 2105537) (lf 2105537))) (node (node (lf 3959660571) (lf 138549404860500) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 1135026961187029064) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 9002920912068589207564) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 1581217) (lf 810733700471226396) (lf 1581217) (lf 1581217)) (node (lf 59928551661581) (lf 122608834625556) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 882796790993436708) (lf 7852679251) (lf 7852679251)) (lf 3260781))) (node (node (node (lf 1122313) (lf 95668451049518) (lf 1122313) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 8855274923874838855732) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555817045) (lf 13288333382) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 134151559610406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1224996691971784712) (lf 105564055797824) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515701) (lf 1080966172667183162) (lf 1515701) (lf 1515701)) (node (lf 1876069) (lf 9127297032) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 8117459212916736180292) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 1135039060579942512) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026932878448541828) (lf 6443155540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314408012) (lf 134148203511828) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3424585)) (node (node (lf 56628540203047) (lf 7527136358968959959068) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 108864469516324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 12348489764) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 11476787339) (lf 98966986031156) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 1135006070465953844) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718556749) (lf 15570108511) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609204256988) (lf 1098976173398392882) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12013756563) (lf 13087014984) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 8043699256020504772672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 9003001974662858768392) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 9003056050843736145988) (lf 3195173) (lf 3195173))) (node (node (lf 120957017759884) (lf 810727104206766096) (lf 120957017759884) (lf 120957017759884)) (node (lf 57729259986953) (lf 122604673794056) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1044936275599491092) (lf 1957999) (lf 1957999)) (lf 3227987)) (node (node (lf 7046897701) (lf 8043699236229295472668) (lf 7046897701) (lf 7046897701)) (node (lf 63228026200147) (lf 1099000915765919782) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023667) (lf 14093533220) (lf 2023667) (lf 2023667)) (lf 819744752043212816))))) (node (node (node (node (node (lf 155659) (lf 864770297789153296) (lf 155659) (lf 155659)) (node (lf 32438747488267) (lf 981870486714220572) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 11409285162) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896681) (lf 1098993765584617508) (lf 16577896681) (lf 16577896681))) (node (node (lf 1155085) (lf 864791194952532022) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 8855355988668131672116) (lf 33538930286613) (lf 33538930286613)) (node (lf 105180088500219139439820828) (lf 16376127604) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007727) (lf 115460666966066) (lf 1007727) (lf 1007727))) (node (node (lf 29139004465157) (lf 138551552344136) (lf 29139004465157) (lf 29139004465157)) (node (lf 68723570860085) (lf 927847082126590016) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118569510) (lf 9395404812) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424553) (lf 134153707094086) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 864770298124697616) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 891820483057057812) (lf 7449960495) (lf 7449960495)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 864776894657355804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 864786790799114286) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1004411580903374904) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913526968) (lf 7231925408891845099558) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 13758505101) (lf 107214866546746) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 1062924286098046984) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 120958627840056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12416376969) (lf 113262784675918) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1135012667535917120) (lf 1581121) (lf 1581121)) (node (lf 7584161865) (lf 9395732492) (lf 7584161865) (lf 7584161865)) (node (lf 3408183) (lf 134155988795496) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140627507527822) (lf 1134986279256752144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 945860934504169484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723048) (lf 15838576660) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1105927) (lf 1105927)) (node (lf 1581201) (lf 6863008549512073887796) (lf 1581201) (lf 1581201)) (node (lf 138003542139083) (lf 13154902084) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 7305793449980110340134) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 927847087293972544) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 864793389479493690) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1098989367538040892) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 119857706958938) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 112155958083660) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787)) (lf 3522881)) (node (node (lf 417827) (lf 9297969746852769595420) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 122609640030228) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 828755793682972708) (lf 16443662547) (lf 16443662547)) (lf 3441009))) (node (node (node (lf 9731907717) (lf 107214061436974) (lf 9731907717) (lf 9731907717)) (node (lf 6863008549520194945170) (lf 864790090139303988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605909) (lf 1099000917913403462) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 1044928579018129450) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720655664502898824) (lf 1135012667535654947) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67624059232299) (lf 918839882200711232) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852630117) (lf 8117450172732132589576) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 115461874925636) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 702640712344371216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 138546787385428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484331) (lf 990883183660941332) (lf 16980484331) (lf 16980484331)) (lf 3260747)) (node (node (lf 1035927981531652258) (lf 864776896805077020) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1826852) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 491556) (lf 16980549875) (lf 16980549875)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 927831143100301328) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 981870487116922908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133055068520594) (lf 1004410480989077554) (lf 133055068520594) (lf 133055068520594)) (node (lf 16577798329) (lf 1099008059235991588) (lf 16577798329) (lf 16577798329))) (node (node (lf 42333143965709) (lf 927841589735833654) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 927840485727911988) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053652125) (lf 1098993770618060882) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105591) (lf 9002956961756329164850) (lf 2105591) (lf 2105591))) (node (node (lf 10182981059645553156114) (lf 112161125482572) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 68723839311901) (lf 9298086860234290741312) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 9395535884) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 127556905664586) (lf 3309867) (lf 3309867))) (node (node (lf 1319063) (lf 864770299064221712) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 945860934235734024) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 990899676335603732) (lf 16175194343) (lf 16175194343)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 107212853280796) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 8043645202929371578414) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 1044940129259290680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 8707664934791293583398) (lf 8389615707) (lf 8389615707))) (node (node (lf 7526974222789667537028) (lf 102265520832570) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855654) (lf 9298023804341949300790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12987084341976450695200) (lf 74770817515528) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 8560235107285029503032) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319049) (lf 119857706909780) (lf 1319049) (lf 1319049)) (node (lf 96718788228421268288241696) (lf 112156629106760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 8117450174931155845132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391803) (lf 9003056058540317540434) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 783712102706954268) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 12818087956) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 1098993765584617492) (lf 16175194345) (lf 16175194345)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 878301994572759086) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660560) (lf 819754093865517108) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407790235) (lf 1004418178778546244) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 9002893904764476096550) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 105558888153123) (lf 1187857) (lf 1187857)) (node (lf 4362543157) (lf 1080966172667084858) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 7453286321284087955464) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 16375513148) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 14698111123) (lf 14698111123)) (node (lf 46734412161093) (lf 1135019264605585484) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 91262015537172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741)) (node (node (lf 3557072901) (lf 837755297430192156) (lf 3557072901) (lf 3557072901)) (node (lf 121509793800333) (lf 134155384815636) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 828760191729549348) (lf 16846315731) (lf 16846315731)) (lf 3539313))) (node (node (node (lf 2885787659) (lf 819754099167117364) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 918833285130944564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 120957688315946) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570207763) (lf 112161125400648) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 981890277923422272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 120955406614536) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 134153572876356) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 7084333429808762830864) (lf 121506572230797) (lf 121506572230797)) (node (lf 126457663250626) (lf 105012487553032) (lf 126457663250626) (lf 126457663250626)) (node (lf 139104396091597) (lf 97860561813524) (lf 139104396091597) (lf 139104396091597)) (lf 3359055)) (node (node (lf 3825524773) (lf 85767544700956) (lf 3825524773) (lf 3825524773)) (node (lf 999912930287337614) (lf 134155384815652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 134148203708452) (lf 16980549813) (lf 16980549813)) (lf 112161125400643)))) (node (node (node (node (lf 1204359) (lf 89619862126608) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 6862999539014284247086) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045651) (lf 11946156082) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248985273) (lf 7453250308979743342630) (lf 17248985273) (lf 17248985273))) (node (node (lf 9887797112474035109892) (lf 100066497658934) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987297813) (lf 1080962874132299828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135028616763637916) (lf 76974940848136) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 107764488110136) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 112163273048140) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1135012667535818816) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 747674507984289804) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 9003074068540780544074) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 9298023783451228373008) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 105012755857420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 13288128532) (lf 16040943791) (lf 16040943791)) (lf 3244381))) (node (node (node (lf 4630618117) (lf 89620667334684) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 918829986596061230) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 778300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255266907) (lf 101166210285606) (lf 8255266907) (lf 8255266907))) (node (node (lf 3154255887) (lf 1080971125435793466) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 1135007169977581622) (lf 101717107957911) (lf 101717107957911)) (node (lf 942181) (lf 1098953083654012936) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 909834881834975292) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 6443139139) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 6443139144) (lf 17248559289) (lf 17248559289)) (node (lf 7315742763) (lf 111060070252556) (lf 7315742763) (lf 7315742763)) (lf 3244349)) (node (node (lf 10805813393) (lf 810733699665920028) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 12818284564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011731837160) (lf 765703198936973348) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 107214061240366) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 7527109350565335220276) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 1062972120760156228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 120957419880486) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035172900632860393480) (lf 981890282822516800) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515703) (lf 8855355991966666555450) (lf 1515703) (lf 1515703)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 1099005860212703292) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 138549404860512) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1135019264605683788) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727060930637) (lf 294932) (lf 68727060930637) (lf 68727060930637)) (lf 3211591)) (node (node (lf 3154436103) (lf 8855274910680699322396) (lf 3154436103) (lf 3154436103)) (node (lf 990904631520952460) (lf 12818284580) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329415253) (lf 990889780730806308) (lf 68727329415253) (lf 68727329415253)) (lf 3252619))) (node (node (node (lf 10403029131) (lf 107214463893556) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 981883680853655604) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057741) (lf 14764728412) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 101167015591986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570453523) (lf 13086933064) (lf 5570453523) (lf 5570453523)) (node (lf 1126004372998078634) (lf 7600977398250670227520) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 8117513223126915891208) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8560280149878373056580) (lf 3490079) (lf 3490079))) (node (node (lf 120957017759898) (lf 810727102596153360) (lf 120957017759898) (lf 120957017759898)) (node (lf 1035941177349128326) (lf 860285394489851912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 882806686598234132) (lf 15906676941) (lf 15906676941)) (lf 3490127)) (node (node (lf 7046897703) (lf 7600977378459460927516) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 13288128548) (lf 2023543) (lf 2023543)) (lf 783715955024183312)))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 15906201741) (lf 810743596881182766) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158293) (lf 1099000916571226162) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105577) (lf 8560054953404329705510) (lf 2105577) (lf 2105577))) (node (node (lf 112710479093899) (lf 1135007172595253302) (lf 112710479093899) (lf 112710479093899)) (node (lf 12349513906) (lf 9298140896832749518900) (lf 12349513906) (lf 12349513906)) (node (lf 778331) (lf 882780298318872584) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 108863999754296) (lf 2023663) (lf 2023663))) (node (node (lf 1237127) (lf 113262784593998) (lf 1237127) (lf 1237127)) (node (lf 1581247) (lf 981890278326222912) (lf 1581247) (lf 1581247)) (node (lf 7584161895) (lf 93467883945996) (lf 7584161895) (lf 7584161895)) (node (lf 3277107) (lf 127558113624156) (lf 3277107) (lf 3277107))) (node (node (lf 1237135) (lf 1134986279256653840) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 882810539720867852) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1062960569982205972) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 89620667432988) (lf 9463472261) (lf 9463472261)) (node (lf 1581231) (lf 918829987132964910) (lf 1581231) (lf 1581231)) (node (lf 104576584825607806998102042) (lf 891820491177246788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 11140562982) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 105557948653632) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 864793387868880954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 7231871349203642138632) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 13288128572) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 119859854393430) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 131948912312392) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 115458116829196) (lf 16846266603) (lf 16846266603)) (lf 3408193)) (node (node (lf 1335331) (lf 810733700605444124) (lf 1335331) (lf 1335331)) (node (lf 59929625468941) (lf 111063492804628) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 909818389160312868) (lf 7852679219) (lf 7852679219)) (lf 3342701))) (node (node (node (lf 1140924423) (lf 107214061338670) (lf 1140924423) (lf 1140924423)) (node (lf 102816619602099) (lf 9297996781644673400884) (lf 102816619602099) (lf 102816619602099)) (node (lf 53332555817037) (lf 14966898758) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 9002956955159259398182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1224996691971768328) (lf 107215269396544) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1581241) (lf 1135009369000935482) (lf 1581241) (lf 1581241)) (node (lf 7315726437) (lf 1044909887320457224) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 111063828348996) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 6641530507245635469328) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 119853210615892) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788191944845590604) (lf 91263491948564) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457353)) (node (node (lf 100617059360903) (lf 7600923335263932383260) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097415308) (lf 122608834625572) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724936101522781798452) (lf 990893079265738788) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3391869))) (node (node (node (lf 13624270987) (lf 107214464090164) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 7600977391653600460852) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995575837) (lf 15571083368) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 107764085456946) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 131954482479176) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 918839883542921280) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 76968230027276) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 9003074065242245660740) (lf 3227941) (lf 3227941))) (node (node (lf 270363) (lf 9297969740255699828752) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 882810539452432392) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211051) (lf 1098979471933243412) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 7046733833) (lf 918820092333621276) (lf 7046733833) (lf 7046733833)) (node (lf 50033483997203) (lf 860288695306485802) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023655) (lf 14764703780) (lf 2023655) (lf 2023655)) (lf 878301992559493136))))))
set_option maxRecDepth 524288 in
private def p23872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ae0e6826a881b0d2c20641e5839207921bac34706e90af619182bc85830c8c160426f839a09ba134c1cd04d109b60e6826c8433072c10c4373868e0dca1b7c34706dd0dc61a38370874b0d241d243a786920e9a208c34b08211166252845888ab129422a4453894a114a22bc4a508ad09de1a4827686ef0d1c1bb502585ae40927fbc34b1fed05f60e6817c83d314640f4503d80760d4a81dccf706a540e607790088e0f1f6438347298fb21ca281bc14902e540d62f0903386a640c63a887d2a05f03b48044d6b9aca35aa374c79b0dd20452816ccfd0fa540ae28b850f0c4d1ede27d87b6a053158c2b584da86ef016c28c83768187031c061802686a70cf41a95027899a006c7d550258646180409082c0a047127435984aca0430c048104e4b8c82123433b440f8696103a6b2d0231aca109c7255023883e106c6b0502188ea405a80fc1ab0602407609e8166a037107c7785019884e107c77940bf82a602fc0d346f38e921bca80bc1b3200940560a1863b07f210ea809c1bb0269404632182f689631274258435f80820d7a807c58f0b1a136a806c32302420af2805c0a302f52c6e58a8b1b07f22c8269ec3af077a34f2796cdb31df610747965009867a00ec0888cf706a5103e2e9840e9cbf051c04e81729c9f1adc2b886749ad735ac72f841d1c9d2f3e5e78c91083a316a803cd851da2107475e440f8202103a802c49d0d6612b47c88330887304fc1fc8438a0070d242a684da86c3010c1b042f986420be2800c18d032e04d27ffc53700de12f410787b30e231cec3884ffd832a068c09a4ffb9fea3fe602781ea9fef12942054ff58a2e144c353425b838e096a7f9c1b502693fc632182f89f0f1adc7c343398d720ce27f7c34b081d3fb609082c29fd7072428781e69eaf0c7c0de83388e273d5c3894fe9816e08c217dc32105f53526190864305f534e62cd859709b534c60e2806f042134ae6958d311a5e0ebc6a44d319a5634e41d68d309a770dfc27183529a730ecc695cd3b1a720ee46954fe78efe1b4a7f2c6a90cbd3d361a0853b1e9a3f8277cc3b507623be27f1c0371fbd3f860e2807304213f7e27483548ea31e6c3a84fdd81de00e414b841f1ec63d7e7af811099fb1e6c37445b58b6a16bc3534cf78ea61bae39d86ea99cf33dc67e841b19cd3f6e26484cb0c9d1f7628c87dc9fb304240b341e38d3a1a640f1823c9faf1ae433c4fd58b4a1f163ef87e10f893f4e356832e9fa3127435784ae8f77139c0178f7c8e13139c32a855e800b13ac3dc87bb0fb61f5c38486ff000a3df27e7c4eb0a6e071403781d1041e3f363bf86fa8dcb1c6c3724fcb8c7a1ad43534fc9868e129c1bb46218c1e18843534fc7847a01fc06583a49f8b01cc107471b8fb61c6a7e1c1bb0182039a7e0cfc11dda13b47944fc189ce13a47774fbf89b6179c2bd44138202104a158c31b05613e3618b8f8c83d3072402d823b03d13ef615a87dc9f7701ec1d14fb98296051c1d14fb78e7a3ed63f487129f67064c0d280e69f631e7c7d7c7e10ddd3eb67ab876e8c7b18fc31e84da9f5707240f44fa980f60e923eec1c90fb93e7e7d48eed1f3e3b7a7d4cfa907620ebc6a24fa99e220ef469b4fa783e2380a7d2c31f06713e8e320848d0cf13e8609f843c9f3f0edc1d78d2c9f3b16142d34f9b8b0a075411843f1894e032c1f84f9980f60e9a7cbc48d0cf53e567ca8eed077635127cac3b9077e34b27c9cd411e420ef47744f918e8a1e963d387a49f1f0c6c1668f8d83660cca7c5c31b03aa1614118818905653e2631d814305d93e1e2c686a69f0b1294190864d0d4d05f62e9810104d505ee0bd818d02f93dfe25e8f7f0abd3e0e35b86729f033dc437f4f7f8f721f6c3d541d1838200d40e84f7d83823dee14981d09ef314dc2ad4f778caa15727bac55f1ee71d347b8c7d70f753dbe1498f6d8caa178a7b5c1c103a11d8e3b187db0e953da600a800d00d13d9e276803b084e0d521b0c3cf06c13d9620f80ef02253d8e277829703a13d860898f5f8e021b9e3e086e68c271d8c3ed86d28c0f181c30986a686bb010c1ae4f5b8c1a187c353456186923d6a2aec561096a15727aec5350766157a7adc54d010a0e921f8c59d07e119f6253859d07e90d6e1a2835a8cf719ec346867c9eb3129c1f847598f361d627abc7e90f853d563ed87628eab0d141b046c18d821d527a9c02f005a355a3bfc7db0e11001600280010a6e083a364c6c90efd3d4628083668f6f0f341b046c58d8a1eda38fc6c90e3d1d5e36287569e9f0d141af4f4d872e3d2e366870e9e93157c7a3c7630fb61ee23b4c6a90b4d1b3636687688e3b1c74385c7d70e153d1606f8f438f461b7e3e586de9e83049409180269e7f047c08e80269e7b19040a584549e7702dc06e47dd80b607aa368c72d0fd21f72198c31706611b3e2c286af093e02dc0d884af0f3a1e8c36886cf0f121b7c3e4843d01b60edc2d24f3980fa08d410c4de3831e065c0bc4277828e052c1d342759b9e09dc6f142739e7209d413982851ba909d673d82751bcd39e66908d0d050234a213bc2771bde09d473e4dcf9b9e0a2413982851bb109de13b828d1ba1378e79d8dcf9bc609f41498dce9bc7378c13c8e789e77376c73a82811d293ce673b8ddd04f23a4279bc05300ae069a79ac043078e0d82799c1b3065d) (q (ReplayFast.packedGroup 6 0x37b2116cfb50459439622d900aa1c7055417c50e1858e04d286fccf1196207cc66150dd895a3d0c85350db8296435a86cc78b0f3d435e0da8178a1ab0cc40b486f10e89434e05c80daa1a3167c12750cfa12e0d4a866c14502e535261098d48a14704f485150cb8b0a3e6c38985a4a19305140a38026a1470c2485150c7829605e23b8c78b0ee143163e185a4a187149c0318fc6a18305246a446cf828618ec36750bf8d1e1a5c33c50bd8db21efa85dd0a51fc142e63568303210142de1c490b58b160f8a2e6c5cd0d4d42ce2c5822ea1631d143d284b08d9b1b3437a50af806e025a856c6fb1ed542ae09e830102d141be187906ea1531e843ae83829edf0c247b750a7816e036a852c7a30f621b7c3ce8fb5016e16147ce87d703f20372845c30f2115428e31882eea1431ab484fc3310cc242763d7873e8ebf1d7c3d1509b8f0e10c2826d04d0b494266021835aa0ff1ac483f50978e0a1d4a84acf430961424e7da86daa123067c09a454f8c760e2421e4215842a153a847cf410585423605e83e4a11706ac23d9004a113193422c4f6f8c6204f418c847b0d5606b424e879d0f3e1cb47d787af05de0bb40b381690cc2197c7b7806f0a6e16fc076808f0ab61ee43bf871b0df2083c12d85f90b121a2a843c121058141562c19054a10b02e41f2837d0b4d420e05b90818662416406d507fa0ba1f3c2d2507d8cc21bce37987e4a0f7050c31d82eea0f3050c21e50778a1e41d60278faa9fdb3fb425650738a1e3eaa838c4fb06b141be356833088af052c22b506d80c60372835c51906e941a60cc80e6a0cf04fc23790658c5e10f2831c1ff19e54186275903f1f02157a2d4c39d07e1168e2d486830b45417e0d684aca0bb06ac82dc6b1066141663708744a0af1acc198505581720f8a829c7b10b4d41462bc80a707bd413e0b48fb109591f3e3a387cea09b4114258404d809a01a2825c13f0c5e41261fc843aa08f12b4822c7a50f99410e2c58230a083143c7fc4fc781ba3f1c2d350358d921d3a80ac62f08753ffe1d88df09ff71e843c3842e9fdb19847f4c7af0f3d3f8e7f08fdf9e8603727eec7450f4a12b2388c7110ded0136025804d034d3d167a28fe09fa7036c2d28fc78dc61f3a7e2c59107e53efe27690349f4316442db47b58c5e1ed27cac0b901b93e4e355847b09593e3e3d885a48e6b1cd43d44f87840a0bba7bec1010ba609b27b7c65f09ce19827b1c1c51ffd3d4627c8fbe8d9f117c3674f4d86463fb279dc1c91ff53cce1a48fc68873127c21c4ef989de3dba69dcf951f2502fe25280be8fd3127c80a47e7876e3be23f0c3bd1fc51f7e0188d3a8fb718fc7c347d980e63d323ebc31d1fd11f4618b8fd28f9707047ee47c9867a3f7a3e0c53b1f891ed624f8fa08f670cfc7a847a780723d8a3cdc4ef1ef91e463598f8e84b3071c12c4333862e0cca117c31d045d08360e2820c84230714108420f838a083a1cdc34107350da60d78f3a86370cfc1b442b386360aca118c31d046108ae18e822a872f0d041cb42af86360aba116c31d0459082e0e2820a84bb071c12e4749862e3cca197c317065d0cb618b832c86570c5c1954351867a0d421aac33d06a90d9e19f836686d70cfc1b544038686100a204c343081110161a18404887b127c21e43e389460f8a21bc49f086d1bbe3a486ee8e8f1d243a347358e921cd238cc7490e311b8e3a486e283171e9c0c546f18f4e1bc23bbc7a70eed1cee3d387908dc31e9c37047058e761c1236cc73b0db100263cd80088daf1e6c36b47818f361e023d8c7cb0f911dd63e587748ebf1f2c3af47238fb21c8a3c3c7d90f0d1d763ec875c8f5f1f843ef478b8fc21e2a3b6c7e10ed91cbe3f0872e8d171fa434546cb8fd21b2a3c4c7e90f111e0e3f487828edf1fa43b7472d8fd21cb2392c7e90e491eb63e087d08f331f043cc47398f821ce23cbc7d70f2d1d963eb87648e6f1f5c39b46d58fae1b5237cc7db0df11afe3ed86be8ef71f6c3bd468b8fce1a2a283c7b50a0d12f63d784bc8f571eb425e46f98f5612f237bc7b309791bd63d884bc83171bdc0c546ef8df2062a365c6f50315002636580088d8f1b1c00446c38d86002235fc6bf001112be0d6849d095e1e7c3f086ef027a059c3ef86310cbe1e743f4872d05060bb27bdc1c109ce3dea175c31905d50bb618c82ec85df0c64177443f893e10fa21dc49f087510ae250842a885f1284217442d894210b2218c4a108610f9625183e4872b0d041ca439986820e621c9c3410725101e1a18406895b127425644a9893a12a2255c49d09551ede1a287b6a04706cc8115011864240421afc34506bd0ce618f83389ff307247fc4361868a0d82801c1cb20053fc61908ff09eaf0b647ab4fbd8a323ef27f0c1b11fa13e363598f8c83c714ec7f040c7818e078a7dcc3491f713eee1a48fba8827174c2094f9986923e627b3c33d1ecd40fe27581d09f130c647c44fa986923ea21aec34506b93cf62468f3c847b0c9411e43f5894e0fd279ac3491e691146252845086b30d141ac43a986920ea21d1c34907450e861a483a087df129c1f743ed894e0fb21f9c4a707e50afe19182be85870c8c16142c586460b12205c34b08150bf619082fc85ef0c8417b42f586420bd20f5c1c903d5079e0e481e683db07240f64f3983963ce2133c1cd04cd) (ReplayFast.packedGroup 6 0x1d5a5b6cb7f17060aac0f88b8f172e038c5b64b8f855600f48b581c3171e2e9c5ce8b95175a2f5e14b8bd397da1e9a5cac32106462e4a5c7c2ab03e22e5414b8b8e972b038c5bc4b938b920a741344b7996f22e5430d8b92971f0aac0f8803d22d63dac0718bed171d2dfe12882ab173e2ee45eb8bd303e22dfa5f6c41f01de3d7a5eed19918b20a740f78c2296ff038c5bf4bd784e20a5c8cc4bd384423154619803922d6313419083231ed61bec38187010dfe1dfc67e87ad1ee22f2462c85c904de003c00e8bd302ae05840578c5107560f2c6218bd717b3086c6004bd78a6e157c18481e297a703bc0854bc9883e16f47b64baf849614ba03cc321064a01e25c1c1f305552dee10d8c0496ef0c84192854300f10aae1558baf17c62fe40ff9145233a2dda525cf810ab50aae1558a4b16f60f443528695231a16dc192831f17752dee5c182ab17f245147d98325063e15cc1274a4b988e2f8c5d781ff14962f8c5d784e517f22f247b5827916f52f265f18baf09ca0aac1d58bf9230a1c0c3a8919306a1292e5fc914514962f8a5ddc0a7049d2ebe8c68c7a970f01c41cb471d85c61c725c1cbf9231a45143528695064a0c7c7d985b7049d2dd61928b6f863e3ecc1274a4b8072461c5b647b38b8e3fba155cbf923060aaa3acc4d104311d5e0778321064645ac13785c9191d0f863ac86f485571d5c15583e109ca138c5ec43e198a613c45f542ab8eae2fe45db82ab0f6645148c28c6318a62e4c1bd8049007a0c8c19281e503ce467400a84c909fe30741908325043230247b58c3b0df60b8c3bf86c103c60d9c63683e107491ece5fc875705562edc3d98a4a94eb13242bd4a4b83fa07fc8a28b788f672fe43ab87b3228a07fc30e8b948f6745143d981ff16fd1ece01e833d03820c84191832503fe07940f39145233a465400a84c916ee08642df8b751ed61bec36086f90a761eca155c2ab17d60b745ea914504022dba156c44108150aae5db918506460c7c8cd8b8317b22fac5ee8bd306f22e1c30e8bd514c2292c5398a7514f20aac1568ffb175d2e1e8cd8bd317da46145ee8beb06f240bc5d74b83976e46145eb8b8718c630fc6329185233630448a28b8317760dfc8174b87970e467c8cd8c1d228a2e4c1bd8c93179240be213902ea33f0de48a281ff06460c7c5308a4b14f229d45398b6d0bf6046c7fd4bd7a33e2f5c0fe91450c3a2de28cfc1ff03f618746174bd7a28a2e4a5c3cc5303fe2e1a5dbcbb704e2466c5e98baf04f62f5a5dbc271233e09e413f8bb696f745145bd519fa33630740ff914516ed46761908323064a079400b826f0996079a8cdc32106460c9413482670996005c0f6519986420c8c62c915b1819464e1bc837f232501e603c8218a32f01bc0494b87a28a2dfa3d9d18506460c940f281e7228a011c00a84c917062e1c1d2837907c21eca8cad18506460c9427f850103da013c5c15193a28a2e0a8c8c321064a463e2a6808504311d5e5fc8323064a1d5c25f81e6a31b460c5fc518b80161d528c3c02f005a2eba3abd18717f11b0e3ab86c2a3131e04381518786460c943aa800b03c9461619183250a32016c0f6518386460c947f55181802a02ba8a5c35522961d4a8bfc7030dae025a8bec4411f3145ee0288374a2f301cc29d8398a2ef01c404b517586020c3c56f517389fa0d828b8c7010f5a177a8b7c039022145b627b8358a2d70c8419191698202174c13751678a8215ea8b2c0410ea9458e7b88558a2c30f443aa471d8002000c108871d04b9457e2df80ed22bb044481685e0a2b717241344a5f8602297a8acc06f012d455e32885f4a2ab14dc69851538daa1bfa4d9c9b513660c0c4e3515189f60f341ac431b86fa1404024831aa29f13f41af514d84b61c8467e8110a2971c147b55149859a299a8a3c4f706bd3fee211841d1ff6408a8a2c323064a450e02781e4a28316142d24319863218c4345510383220664881513fa27e29841818a54a27f0c1c1868abea27b0c0c08d85fb04a60b2415887d10e4b1c9439e513b8d6242060d79080a27326dc53e830914a917362e885cca26f18c433051359af23ab414b8ddca267023c0d48168a16b02f485a5131830e0372897c07f00ea0f62896c0a5036e05e222ac1550c9a11527f4c6ab1fd144ae0338065004d44a682c8332a24f04f4892c63105d9448e2bc8678a2431aac23084aca23f117c1c48f0ca23b1acc88d50d38362434a88dc1b1096144662fd811b0565445e23d81688e631ca4398507d861241f288ac46f08d22d9a78acd2b0fce3b841de8f1481f703fc07d81a6a227149c1c1511188ee11e42388a0ca21f0c840a481a6a21b052417d509b823617ec84d8740a1f3167406583f2a1e7046c87c472f85de1cbc39f50578366415a7f8c63b20f13e4e0a48ff08907120c2ab86a9035a3e4c8798feca18b1a2c862510b811e06a47c991099e86036a6a4c1491a91441e0d68f92a20b18bc33047758eea1e8a881c0ad02e544061298f88a1ff094c1764fe9895a3fa432f4fed8d563fb287ec34b0692114a87dc14902ed43e62fd82b08ee7426c3b950f78dde1de287ac14f034d41f609e863120fa05a2879c7a30d0e3e3a257c47b095d43c61f283e30a021b341cc50ef8db21d4a876c0090e1d43ae7f484aca1d301041ad50e78ae216da6f6ce4503e2))) (q (ReplayFast.packedGroup 6 0x1b9e62f84a706ee2fea290c03f01c601a2259c4ff0a0614045d88b7318862f14281850117622dcc25984ff17ee2f4413f828b0a421b9c5f94b9d856a09ac00b8b9c8a43129c29044b38a02140c259813316e62ec60ff8bd0822303bc20f8110970b058432b8c228dcf013c5ce452198260ddc5f844b39ffa2e14618850118ca31845d88c55184e03bc259851d02221b9c3a78d4b188214841a94d4b8d261a84688d14f0c4d31562808503083a107c620914f18a9309e01c8bd0970b068c35082c10a02140c27f8ffd18ca3fe45fb4b73894e2e141bb8b7297e7129c613837717e52f462538bd0973310541d68b98951b0ad4134438d894a129c1c6838b151934360d88f4499ef058c04b4ca788de327623d8b5e992b0ad40f24c938db2465a647c087044532361aa90ef012d30ce0ab8c3298f7055c24a4bdf86fe0de462f8c6517192f46281850117a20ddc5ef41c38b92070a638c1b30d660ccc7c8902298db43bc1a84bbd83623fb25d8c4a70a0614045d883771779319e87b83e298cb129c5e64c63817206c462cd09501b9310625385030a022fd41bb8c4098ab129c5fe837718cd314e252846908ea2d4a628d0450b49074627281d0984716f46118f64989b010c27d9160987f010c3db8c3e988701447e44c3f8d361a4c25283cf0cea124261ec3b106a930ee2528a0d16c6118c5b34c358b9209b2619c65109290e8e25284a707460e8400684c10ea930c62528bd8985f0eec1aa4c23a05a178a60ec0bd216530562b985b6982306b460484ac821b33dc0864c0d8d62160c0d78bff97fe0cca605c6af1fc2302682285a68dab1b543634c058d620cb25ffd0530e852fb684e865e97bb171c7fb4bd98696104a5ebc4a5094e2f4e2a083a0979b01441b846638d56198a5e5ca0d177f11845034bb98c9a055417d4bb58d5a18bc84f4bb38a6a2eb62748bec9753016c83546e58dca09720c6c18d20d12e9e34f85b6973719042284b99886a2d225cbc29102ba3d847b545e18a820e921abc1c10f4d022e2a683a68053010c02084fd09f60d5c27b808b0bc2107c0148cf496ef08cc7d540298bc2107c70285e1083e07fc7988e0d1a962ddc01449b180e20edc0494029a07e1c0c67e80ef00523b5c0ae810a8bc336942f08ca08fa712440a5849a8e6f124424d81c782961162045c7370116071c2f0c1ff1aad13761408d70872f01c429a8396838f329c64c8ca9192a16f40e3903f0e021eb477c8c9c838f0a4c64e408b8052002c5cb808b0f9632c2045c4dd13622e6c0ff80ef09ba12fc1a18dd5038e0a0c2f08cfd1eca2e641be80491656022c00445e18fa616f42f04b9b897e07fc10081f9173637845ce8dc4973707e410084dd173e2e6c25f81eb1b752e7e14a8bc902ba1f4c67e8f64973736ec15a8dda97330dd46fb49b183fe2e6468889b117352e7615a81ea97371f545e48d0c93632e6407789b097330a5c14a8d0c972f33d40ff8e04872f0edc1cb4a47856a09aa39bcda5148e3cc47068d4b0e6e2dde1488ed68e6f03bc01487368e1b07043864a478f9638024d8c6eb02211cde7af903e8e1b46243d345f38be619d237bc0710a6a0edc7a4839684b33dac18a87370dfd03de07b827904ba09647b544b780720b8c07682110e1a1dfc38f86fb04ba12dc7b546e989e200f47b542598e361bea0eec1ab21a9011e0238c34838719c403cc4f90be9011e5f180470556064c0cd8079173e2e6c5cb8173007a13c413c8f6b0df61c0c3828cfd03860a7c151861b03e62ea20edc3af0a6a157a0e1c0ed067a26c410581db05c6070c5cc41db85560c845ce41c38556070c1908325063e095c1808a1903ba076c37b86bf0a6201ac10c420b81da042a03ccbe3008e01e45dc8039181a09e41108c5509d63dac37d877f0e362f6407682ab05c614dc374825880f301e460a803d09e209c47b586fb0e361dfc523820b04362eca105c2e316ee083410584b916f7001c12e4b7785c608845e5853716ee0844003825896ef07541554a47807a13c41388f6b0df61c6c3bf82ab01da2dec171825904ba12e4374c1d5041901e61908a470dd22ed413c8a5905c601e2374c4f1007a0c8418f829114b2299c1808f6b0dd21c0a523cc15055609e45238079084e07bc10d8c0b0c3a2ffa03cc4f1007a2ecc8c88b7700f22efc5e58531098213441d78f6b0dfe3dc4384855f22ae2f32523c27905560c84191832505c6285c0ea8a46973b0c940ea8a16972b0f2c8be4a4987721f224d8c32106460c7c5238a49060226c2553c9c915520c045534b8f81da00ec8a64b83816e2dfe0d790b896f30c245614047808e2f8a5b6c2210ce9011e12882ab008e13c42778bdc808f0aac5c18b7f16da011c5bc8bad172a07bc5ce4b7996fe2e0c5b68047172e00f414b916b174e0aac0e18bd2808f00f48b582ab03862f040238c8d17ae0aac6498b950eaf07bc6174047807a45ac1558c090eae30145c781ef03e22de40238f6a971f0a445c78b95187930268b58297084e0aac0e187a70e021eb42f085bd18e1301620e8619191d3006007801d015d2e3e190832304e20a2c13485c91861011e01f8069008e2e3a5fcc2ab03de30a25f6c3551ee6156a5c7c33d0556070c19083230df61c0c35f8cfd0ea201ac088810d06aa09c40ab83ab04ce003c0574b6d855607bc5b6475781d2) (q (ReplayFast.packedGroup 6 0x39a8c1c6b10b414606348869f22fb17bc313516f8d6216843e7905aa2d7063c0cf80e6a2c7458c181830f13a9458e57183011425458605383d88de718c409e86f2a2bf18bc09f846f08751bce37986608e6b441c39a90a2a2af0ec4751504f92c2265a78ac10905353b8e0c282ec9a5706c482747e79a563c543f383bf07763b8a8a6c3071581413e0478479209d452e4cb831112e943de18690f692c325844b18309130145262ab91368da31b448515145860a0c1c4f54a41817202dc5205127807e02ba4b0c303061e25821f5c51107d60dba890c2911b51445e23089e4a22b06cc2584fd78af23f5a87bc307159143d62ba84da8e931ebc32d45f38d661d2206bc0d7095917ae34c85eb0ae217cc8074f079dde3c1c1bd8cf4a1df43bc186830f12bd43be4b6830b12fd43ae008801f015d438e0059180a1ab0c1455f4ff988f63fe23afc75f070542e64f38ac706122c9a85bc30313a142ce18189ce86e714441b94d938762364a855c5571fd9429e06083eea13f151c10c509d8a220dba84acb2913d20c245644d9d9b3a369c1d78d8aa11b27ac2318b228bd717ac72749d985fe0c2c18689d8a10b43cc1298ac680ef15141d2407580ee01d40d3508384a643ca368c6d1226d2a0e23b8461150541be0ea9118a0d30d9483484b0a0d7142429750698eea42327eec4731fb9098e13190e2a0a715bc1ea412585820afc0928faa9ff712047fd4fd9827a0c147ec504b84be0be281ec1c9039a0afa5e5c599179540b63e58f1aa00b03340d34ffd835a258a3a4c1b306161d223b8cfef08b1153e2a787711bc11dce05e811b0ee53fee32f86f38de6059a7fcd0eb226d1dce1b285fb0ee53f7618680989f932fcc7264fc59d523a7c1bc8e9688af123422b46d58daa025a7dbc11b085d137626e8e051aae0a0c6ea47738ee60f92770c46507123b827d9cfb31c012ff65fe8eee9f67300c6f84f9b832e0b123a4c4791fba1d227c0c6af09613db635784a885671ca41594f65996237c41bf8e009ec300f41aa4f459e8a33ca7afc0fd034d3d5e0aa814d08213d268b186fe9e8b3bb41bd8f0481af3d0c06b4f3d84a639ea79dce9719ae0dec74f4e6b9cd239ac1bd8ccc82db1e2c39f416b82d605fc0b645f38d321a442f94f33852e3cc62138b80895f1aac2574f17879e0d6a339c4890ce53c0e02d8faa9dff32c477f8df097ef36445fb8db49bf33dcc3e440958366025265bccb706f637e277fc37b1bed1d7e3af84b08133408c7c88748812b1acc85887488003026400080949a9b3bfc78b83b11a99308e0db817284bb16fc076825c800f044c00380968b83107c61140f78b8203da25bc27b096d3b66147915e981f06bc6074b7188ba2dc25b9c41916e533de0378cf697930a545e44b97806a2e5a5cfc4e7173d2ece1d78bb29daf06b488b4ec3835e420a257c307095d3ade8a28f3a9ca70c947994bb183622ec25c0c4f1170130f601b8c3c8dcf138c3734c2f806e30ba0edc4e903b5394623191149bc302f485b454f8286153a6a5c1af214d33860d8900498df11a4825443988d210e2632c31d1f35313e2788c4e98a711fc6294c618612449a62fc1ab20dd1f8619e87e08fbf0cf43ef47c1838a1f023a4c6b30e91316e0608fc48d731ae47ab4c55894a3cf2627c03d06a1140e28085031ca131166228c4f11720c044234c4f86060c3c4124c45914223a41848828988713c42118b80988301bc29b820e987f11041d3450b8a12142c3534b778a1e2dda616c4f722c9309e1098bb8984b12b43ba83e498430a2c1478cb6983f15141d44c1380aa069a607c32b1f6e1f5a5fbc421084e36c25facc0f17ea2fdc1be8eea97eb2fd46714c0f981e2fd46704c0f97ee3b62601c3791bed2ff678383791e4d137626e827f052e3a3226ec4dd1b512fde1bf837b1e052fd6678837919d52fce1bf837b1ca51d5e15581f30ead2fc62e6826c97df07241a385190c792fa63cb877c97b72f6c1dc83af1d852f6e75d83b31d6d2f4617f830113852f3e2c180b90e8a1d0c37087770f62421406e4bcb8b2a136a5d8c0b722123f825c8c0b90b060f92224c08308920e9a5c0c03d229502fe0dd80bf2256129487a4b7d8b06302a5b8c7e921b212aa3d3c1ad02cd1c860d891208e3f06ac85546e786f240f225ec29d04d50e365e58a0884b7096c25e8be704b607fc1c68b8c897b07f41008bdb229e2dc212dcbdd04b612f40fe8be8897b096c5ee84bd03fe2fa225ecc2d02662e4212dcbc517ce00ec373837909c6096c1a987530dd603bc804829103fa30840ff825b02662f140778b7122de0a445be44b3a292293a209d173187d07060e087a71f9a1f021c6d14f0266309212dc25b17ba0e3420e8c74871b2ec4625425b97a213940e08bb10dce0cfc25984a5094e0e345fa8c5b052e107c627834b082610347fb8c0f01d2007400b84cb0b7213441d48c4503fe2e047fc82a71f56096c38f84bd046614ec601438d97a200e427281c117621b9c19f84b3094a129c2138379179e2ff41a58413081a3fdc60f80e9003a005c26585b909a209fc1d48c6f071a096c15381ea871b1c8438f8751097a0d44151838c97a32ec45e88bdb084e2fba5e8cbd117ba2fa25e8cbb1083a2f6a5d8cbb109863fdc27e8c75083e322a5d8c35f171a07fc5f34b858cea12525b9c2951709) (ReplayFast.packedGroup 6 0x48e46a3523b918a230c0134fff9ffe37ea91cceef077a3ca291bceeb077a3c9234fc69f212e0b0a91ac541074d455e69291571d2d475e1eb91d707bd48ce1de8e02a2a700d47b59153012148c626a84c70af5473e26984c50af53d7e0e591ce82470c8c0918f5f245f1804160522da19205ca915c03302ba025a914c30915811dce2c58772a1eb43d433a52278a6e157a747c9f9169e11ec5a5440781de107c2de84069ae73a3c6ba841b1ae53a3e213841d1d1d02be1e38043015d489623d81ad1fd13e468f18f9123211e2e23387e88f0b1e2c3c2459b864a166c3535223836e028c0bc41538a1a0dba0a7c153029d480601f9200a43b0b742fa474da43a1972243c74d090d488610d8bb8a43f13e42bd42f982aa193417c521d8fca1d1c198521b8a1a45ea90cc2df049d053e0a78026a3c3478426d5217814a0f5a844c15521114856322864909b5484e2c88f58a423190433b520f81820fca906c441187e1344205520b8f32121a904c037072a1d8c1a85207806a1e6a1cdc4a3093e01cc29d839a8f2b0e4c3ca8be8a40b1aec2db52038f723d7237bc6f70bba40fa1cac4a3093e0e528ffc427052e000a5f4c49f093a47fa201c49f094216f42014485893e12842de8417090a2fa42014485893e127432984170909480603d8026a06b005c7f747c9893e128420d85bd206a1f228ffc653090940d681a84028727128c24f853507250e560388394a3fb057c2434405893e128407784048f2b3d543ca51bf891e46fa8fdc535073147e632a84e70ab11c460e28710a3ef179c2f68bcaa3eb0c8c30086a681171ac48ee4085810a022a8f9c52d0a56136a79bcf3703d93e662e682688b97173c2e586a68b8b2cac5a28365168d170e2e285c30d4d15367cc864b0a9a0bea836c1af20d9410e05e9042a3270c3c8c951f18d6242c60d990b0a3df17fc2fe84daa1eb159c87a51ed86c643e28f5c6b523d306f416f8fa49c971ad42f78e4aa3cf1aec81485fd0bce189a8f2c5830b4944a60d791289f8f06bc05c86b10b063f1a7a6c2d71e9944a689480dca3c71abc88d51e1803e0e9a8efc30f03b947762c280b72185476e02191d989ee3d3a8ebc541075147561b7909d23a714543535163a27e458a1edc3db07ae474627d8f4e97ef36d480c8bf6a39f072411e51cd835e402202ac05506e1472e183830d158547260d78330a2c72bd417f8ad09dfb048409a4ef7a2c636926cccd991e12108c76d4ef39dee10647794db59b6a3bf28e3c5c904dd4716034804b00a20fca8e1c06312fd47060288068a37f15e433d4ee38a920e82158c7410e7a1ca43968ee3056146f634c868d0b6d46ee0de833884b717bc33d41158a5a14ac31e410f84b631fa001c1150006043a8dcc50d0a5d30463578c10a36f061c1f151b58fa6308c24d51639b160de46cb4a158606285285cd163217146ce35786ab165146c623a845d13c9466e2138d7ea303149c2d14b6d96da466c8c04bc989ce2f225cfc033173d098e326826288af190422b4f038a323c0a633c4a318cd432e18e90caa3371a6434885090bde19d22d5d19b1f0114262d58508a35f3aa471b81f31bb946b67558d25077a3a5a759ce5903de380271cc1f703fa370a6efc3bb1a49307e71c8eb303e6377a56bc083183d1c1e0e582228407080c3838740929b2c0456b83011401250e4a1894d07f224ea8d5c1f31a85469e0f98db4a19f2c4c4f0846316212db60998b6ca12f013c674474d8f2e1d32823c3ad1a6d11b6236847916bd3cbe5128a2b060226ba6dacf2f083a36d26acc41b084e35640f98dac9ac335840f990191df9381e6ac8e071ab9356620d84271ab135866a98d6103e63642819c03b007a355a758cdf11c9207cc77545e589da00ec21390330bc92db616e8b6d22d531463578c511ed92b561808ad4996732cc75881ff03e23982289c51303cd40e6392832a8e2314ec38887c09f4f1abc82385a4998b33148c84e5b9cb63e9c67950138a7612da804ccc520b533ee2108354998b1f3c8c64cb3998a32cc0f98cfa9d6338240fc8dc29ab735ac0f88d5a9d3b3cfc8094d7f8dd213c401e90ce9af713b481c4d779aee35fc20d8d7a99f303bc20e9008989f1ba484b8c4e96db17bc34c869116d9336615282b5054532d633a91730cf132a68d38ca9196a32ac0fb8cac995332a40fe81ef198d32a66548cd899d3144c7d54ce59c060ebc6fd4ca983e632ea651cca3084e10747584ca39d3a107c74c4c9f99ca327c651841b195133966728427083a33e2672cce9083e3392703c41d1c0d337e2de85e2995f46ac66f8caf03e632f28d5d1ab1bd607e46dd51ab83e207fc7214d5b9ad607e470690191ab537ce6f98d53083e37d2284c509235313cc2975195860246528d1ce1f2345469e8d3820103ea39628d3cea903f238da70fd1a51c3e32c28d2c1f503f637028d1ce371bba07c466b50dfa342437a70fc1ef198537366e681f903fe36da6e6cdcd03e2387a8d0d1a103f207fc6e051a19c0207c472c519f99ba3b2c1bf8eb89f7f00ec2138fbe8bbf16f42ef519b8d5e30228ccc463169145ae0dd916b0269465609e81dc81f703ec2064dab9b56106c6c75193827e118c3d351918d620cca8c6c6b10b4946267b69045a08a168a858d0b11f19461e357904ca30b06cc1e9c6b309623e4482b40e787a6)))) (q (q (ReplayFast.packedGroup 6 0x1aac24e81ed105621042288855063a116c24588db119a0cec32d85d50bba21d41c5879d0f121a2c46986bb08a217ec3c5888911460b4c12f81248717116c46f86ab09510cee22d88df0d561f8c3d284a880eb237c462892311ca07b441580751072236c172c349123a447c46440758ca201d42198490838f02dc079c1b1221212b203ac1ed1056236c46683490696071c34c88df118a248c472884108a221543f6834707da232403a80f30362092c40440f583da20ac0a5817281e702f42c584770d56127418e833b068a0d2c2568c250f3a1e7c3b7868b0f5e0f8c282865b071616ec2ec86f50f0203cc77383b11a7d03ce214840901e603d4365407588a221540f6882b06920d2c0e38699068e0fb446480bd119a1a7484488a30042134c10c814b094a237c46284770d561274420831d0036021c0b880a3101201d40d88117095a3fb43ce879f0d961db417283c11cda10746b6492391be248c22d845110aa161462849238b3e237c0f6882b0ca220e446d846112460d141a48f21242e473a491c45110aa161440481b11f4d247e1a2834907a921061a4834b0c622102217c45110aa0d1c1a4857d0b160fb446441ed91be11ec0d686ab08a2006c1a284cd06920d2c466891f2112228c09e83090c6210bc43a84ad1fd21e743cf872d1f5e31843d38251083e109c81282dd1d3207b444482a91ac9247e46688df11b6234c23d81ad0d5631bc86c84ac923b0d1c1a48fd288a309042284917868a0d241ec47e78a4e169a1eec34506920f743f388c492271b7c3d184ac92230aec0f5481586920d2c453908911f11fd623a845d0fea20e440a433983720ce2486c3af1e19114611f8450915b0d241a58b9a90bf160c8c344afa20e12bc7b747219072236a228c24308a110be08485dd1ff50fee1a788cc823304641fd842e88a320cc46488e510121144476872110be2022228c80908a2217e03188c088a3239441988c90172237c22888db0362037436f87a31fc21174466445186920d2c22b86411056114422d8489118a237c424c08f1a1920ce2ce88328e431c8446f4841914618bc84488da8e4302e40d880dd0dbe1e8c7f08721220e116c46d8839105520ce1a3834901960fd2367c6cf10662104486885f068a0d2c6738849068a22b47744849868a0d1c424485f9072006c009834700d2316c0bd80a510bd24361a286191dd20d1c1a5890906f23c2420e8d9a92133cac20e8db0915b0d2c20d8f1890933c2c1bd8efa908320e41a28349108225242328467122e414c4ac484190720d141a4847108e61174489905312a120ce367884110660d144568ee890670d141a4847108e620cc8298848915b0d2c6d1841d1e31217e1a2834b10be0d3c45689091246247c23283f91de124261a7834506920d94770893e915b0d141a3834b1dba3b6c20c8d8690bf0d141a3834b1226242448883f906ca366241cc14b21f91b3e41c817b057e052c4988149115a066409b8939121a233436780a310211b3e35981b30c761b3c48e923f1bb11b3e1a3834907ea16742c8885f12761b3c6ec490d849224327e9c59107d9307686990931839243615f81990146204492289390362021c0a58931068a0d1c1a4893b0d5e0fbc48e911f0b0624341ea85511fa549161a38349016e02e4922467d819619f2927c25f245d491648e867d10bd3766056890c857f06d40bb41258c020afc81581249abb06d48874a5f861e26ca4ecc9b313b2297a6a8cd51052635d26a8cdd91aba09f46a84dd984f60a546ec4e9b8cde19a43534d7d9afa3a6c20e8eaea46f14fc161516785aa4032889cda9083a3c7284ac303226d401622f847908e2281a29fc51522f514f629e853f0d4d309605e858b184901d603a900495cb15dc2b484da942b3b2475c83bb1a4d1b46355847b0da10266231809893af425450a89d7061e2b9250ac30114293a8e1d78ea2a153179c2f684daa07706c489e4acb86222b2a76ad2371a853a3601d835096f70b8c5bd82109d130f248b343738b220dca743c1ad08c612b2742cde703f63372741c4791f4d39f68548f808f8b3e043d0875d222516863e285a09baf40ec0014dd388822f620dec1bd1df9100602483430d821afc200831a9b0b014c9224029877a00a473f4cd58a92111c1d34b97888e3b8a014cd7107562e5c007875509ee00a46ea81ff1d152e5e6e98cd51baa3a1c2758b9699ab375c66a83b71b09375e1df8e889ba7335401483b7077e374c1d5835909fa3a3420f8e869ba70eac6e98e89199e45b47424dd39ba6333c0ff8dd69ba707fc6e94d85999e3a0a66ac4c307560d625cbc0ef172e39ea014c3ab076e0efc0144cd38b8e333e220841080530d64874835b09823354667800d005230fc6694d6f85020a4c14b8d6e9aeb35d413f82911cf935d66c282791ae93aee76a84271d753d363008f4ca0b3416406c524d84be409282ec30120b947a609e830902d1273635e91e8936726cc4ec91451399492e1848a5282f302b40bc524989a21042087c10f0b85491e2e6826e85d704f4175515d8b7a03bc8ae52458a1e3eae11c8faa81b303640c080dea4871ab409f846f03b9490605c913aa47f117c1c4923d895a436421e472f8602417409e872ea2931aa48a45045a08a3f827d6cfad1bc130262c286af1812478a6bbc4430815328e6518d76a473) (q (ReplayFast.packedGroup 6 0x17cc51542db85ca0b6c5a385f315210b9657c8aab08f2075472b42db9f1a1d0439482db20de293a16dc5050be62ae2140ca09135e28144e589bd13c214143928790848b1164229864109350496092830d06162832092ca99061e26f2052c6b117fd006e279857a8027091447e8013048a249c00d887f014a0d1c16e894106ca3a7a009c125048a23f41408833002610bc3588245014a206449381af179e4642140c42f064e4344009424d8a4e3022122c7f5085d009616f83388037006c01286cf014a0d141a381331f8a186489a4025814a0d141a3805d17ea189419d837b1d2d006e122801b09ae09c4012834b06924224136843308b6004c05288f7102a23f47b687a10e52420c812888a803723dc47c88f507f2029400d84cd06963a94312813305ae07ac86f4245848a0d2c1a488ad2112135c13884c50bea009413684dc848b09141a588f711f223c447a83f908ca3c62122c349068a1d22010cd5b193d004e16d82810852006c172801300420934408834718b609141b487f511310da61e981d506d10f4e3fa886686d31fd443380a5124e410c38a872922322502126c0a5068e222c4058c5b048a23cc42b80bd0b16075411887150e52446447b402180420da4126880a86d30084228801b099a07ac1a28013068e09343ff80690ff20f4c0ea86251982331c1bc8cbe85b7133405284c5068a0d1c47f852f05b6008416f8fc485b71fd44aa4281819e10a400d82e5002601a414086cf11150a06009801b019e01a421482e5099a07ac052884511fe0a0465d81d50486215a140c0130036033c03484cd03d6135c012861d06d21144010885705b607541358877199232ac1408cb886d3033c1b488fc908b10a4009801b019e204603486cf814a0d141a38bf50c4a335a214c01b05ca13340f58429108a20443678345069618743128d5a902323d403188108d9f029436788fd0fea114442b81d51c6d1fd605283dc8d9f029403186cf103220440ea87f908a231c422d87f4908b222c03187fe8853092c00d82e5099a07ac2628345068e23fc297889d08520754120886a8fcf11c463846cf814a0d141a38e3506f638ca214cfc917e60df472343dd8d6642c21e9c0a519ad0cee05283471d3d0b967a683d306760b921e9c451204d0b9647f82d705ca02941a28347069624ec4a18ca31d423a6430c83791d5d0b9681284d7004a0d241a59089116e09b44aa82e506060c044ae8e4b10890b9604a80a5814a0f4c172884e87a70f743678327014a093c09280a510b60f4c1ee81b31f021e8c3d886b10d9e10a43f340a5898a1b3c26683d30a5e006c1a28013068e029242dc6cf07a6006c2628345099a004c1a3852f10b63d3481380a5848202923f6c5fb0fd9213e36783dd059a2272367c91d07ba0f4c12190271e9a216c0d986b3059a224c42786cf1121216e1ee82cd113120be0da81728bb316147d6918c87bb008400d801307ba091c03443dd898a0f7426683d30a5e0d141a38bf486d3202c0d786b30962216c3d188f30dbe20cc1b4885687a70f4c00d801300d223f421788f5058e0b3c166887711164094090825f1fe6229c810882e87a70f4c44582cd0bb10f4e2ec8601058e131426688fd204a3d3416781b3204e21dc12f88a7048a14bc43a83d30606241a43ac6b522f9216e05c8c5890ab0da484987d690833d0c1b4483982423fca415c6970ced1e2e6a68d3d1dca0edc69944298f1610a442d480986020cc23b6cd2d0eda34fa3f6c3f91f6d1e2e2c1858b10d51e060d890a48edb106c6a3474987aa08841eb472183623f7a37acbed18bd1b3e2c590688d971ddc39d8389236e419232dc3092039176612380208b77050480a456f815a05ea2a7c7490f3d1416165906e89a71ac42d344ab87623b1a217c9cd004110a62c2892a881318bc356865e87f7067435343e5858e40321f1c14905e90f7612480208783297c4ec438b8a6a0ebc2ad433b84860b968138f4c83db189c07ac6970ce902960348bf480eb117c2a74021918203d403a88ed068a0d1c1a490a71192008446280a51056115c46d838907f63b7a052c021118a237c460834701ea0d2485388c908a2215405e858b035a11e4052402191be23041a380f50692429c464845110aa02f42c5807511da07b401088db1056118c0d680a589561e743b783e506ca234a010c1ed00420d1424780a523ad07b624488ac824b0d1c1a490a681eb1144127807511da009400d8021068a004c1a480f5247615bc1ec880900ea23b400d8013004a008407a923b024a237c247882b0352116c2288855016e021c06d86df0f4612aa092c07511da006c0098025004203d491d856f123d03d607a880911be06c4092845b08a221540f688db1bc21dbc3ce84aa83db01d447681b108b60d241a5908918aa190441588cd011e434c451807511da1b747d78fd910ea17bc727412580ea23b445688db05ca237a03ac07511be07b4415845b08c21c8207ac91d119101d603a855111be1aac22888550676237c355845110aa049440480b7036212b43d186df01ea021c06d40f583da20ac328838b092206d407a438b80ea154448b412580ea1544012801b00420d140098349024a092c472855707b248ea19dc3dd010e04940e38808824b07b4051882a80eb07b403a892311ca1b3c460407580ea10bc49188e511be) (ReplayFast.packedGroup 6 0x17ce06f81670c2217f462285790e0e021c39285f311ba1e1641f8301116517ce2f988c721a61b7c3d191e28be707340e48785060217cc41a4785839a072445585f3a1a61b7c3a18f8d07ca17ca392c80510020c043f945fd803207240088de71c7e07c40348cdc87c7192406f8167039602b41f182230aa215e432585fd11ba24944598957102e160c18191cc8bfb17f44078805100220742c181b3060640222fec1cd03621c943c282c704e60a7c2fe47858f0a1f3c46388e90b063e9c23988ca8f9f3314181858312591e1645588a10b063312392c1c91bce38fc0f990450d9f116c0bd464b81be059c0e4881b1252254c47188b512b602e41818de71c7e07c40f7839e8c93090406f4647a3061f3c6024645835e4642308c1cd03960bd417b81990d323d7a2f9c2cd0be5135e14f81cd09ae0a8a2fec87311060c0c43845f586064722197c5510445059e065859d1ebd04263c287e881bf219406f881f0212273442981cb0d66059c43686450d6e15c44288223010e465422d84630cf219044314167939a214c35980df103e06ac0e681cb061e11ec0b3885105fa0bdc43186292486428404385510e0d059e4e6885301be207c0d58167010e465206fc86501be116c08482c910b211dc22f886d10c61adc2b886410cf10b2605685730e0d037e1f1885102122734429824b0fee06bc4328167010e273442981af0d6612b43d186df039231c48d280de82cf04244e688530e0e15442b8886d060618c4850410990ca273442985f502ce04246384167839a192a084c5f502ce042440f91bf10b221742388864821317d40e682a310960b24084885c8593059c3228851139a214c425830b035621a435882c9065e1d14378901f08b6059c2fa89cd10a61ffc33d41678bea2734429886d0c22207c0d5830f0bfa212c39287450e7a1bc4396816710c60bf44288c610812191c4324409850619220b3c9cd10a606ac392873f0f5e1d1437887410e520b2418781c9027e11bc204816705063d3442690f310c118462fa81cd0c22192e163864b0593273442981c905923d3442646118d9e1cfc3d7886910da17f41f18851109621943088631139a214c1818fe508e62172367c86d139a214c1f188510606301443446118bba21722fec5f5039a0a8a2fac9cd10a617f443685f5061e0c0c40f83e310a117d643485fd0bea21b42ea89cd10a61ac4308881f07c6214436786310cba1f943a38c050deb0734163829e8c2317f443685d5139a214c30888630fa21022308c9cd10a621a42fe886d0baa1ac417e88510c62184437a47d18fca1d263a38c5e8beb136426385f4881311bc2044725939a214c18681cd03921f4416382c9201a21321f1c1cd03960f8a2fec749103e21a439289cd10a607340e590110fea17f411187ff8af2216443287f988f2405a3a4c7490fe910a62bc84288feb273412747498396028c111867120151c964e68853039a072c808885105fe17bc42546cf839615442ab8223015a2162325c2a1109519260e68d751bdd0bf60aa82fc8c8f0c3c23d81ad0cb6464c3d3885110c604dc17e4645839a072c8084611890221722fec6b1010e029c1208859103e2144180813d03ba11fc42e45f3910a417441144d7898e136490e44cd802604542da44c59082447224bc03b09da3b6222cc1b30b060292217c6090c2a1a9a086c03b01de04341a9417d885e05f2228c6ad17da0cb2217c5910d7606440cc86250b6e08840b94429815a1c1a1e9c5b11f3d0e7e359912886d30c34501434b8026191c32591f282fb164435d817d0c4a439a1a3c80100c62292172c7f300c620b20bec5910d7605f43128c1485b720740318902850311a4240847516d505f616d8591019203140d284a702fa1884295837507da15241d3417d80260b6c2c886bb018a16dc2b68565074e05f417291ee82fb164406286bb0b6e0b7c06080cb0aca0e9c1f6821d0ada125c16b80c903ca0b7416381a50332129c35383470c8e0bd4135817d001e47143aa861d05022fdc64f81f91ad50d1e3538fdb06e90b6e00983470696192432291f30b221aec60a82da86cb0c2453643499a4e3b240af8d8085b7004c16d834706920d2c324864523e60b7416f864d01960b5c06481e5058e0304099849b05020da41b289b3195d0da685c8cae86cb11d4659434b8b221aec0d284a70c221a9a0d4c1ad035606a44c943498026164435d81a50332129c32084590c421a9c2e585ff205216da1a3c2db05c90bf60e681cb0c9a0bf2172c4cf05c90cee0d581a910090b962c880c906ea0fb216dc0130b221aec06582d70192079416f82dd058e030406281a50162129c1ce839f05b6188435385b70bfe17f430585510ada15c4110821d09b62ee4622833b068e06b465782e500ba19fc1a58349103a18c4400434b8046004443c923b121e22a448d913d11190d260d68479011e035a1a3c1cd10fa245440b808f1cf10b9617286b31f1a1d0439f87290f5e0d144368883113e14144a2434588f6198216dc01307ce0e7c1ce85910d76032c16b80c903ca0b7c06086970c8a190432682db0b6e146c2b69215188a04cc657433b8fe620fc41488251042211c411903b10750b9647488c32216201216dc0130b6247cc875870685030a0416d8b5d1346290c54a8b13157606a418590390a090b6e16d8a1d147e))) (q (q (ReplayFast.packedGroup 6 0x311407b81db220e23720edc6f1039a072c62f873f0f5e076c459847b1dae1e9c04382230aa2198c2ea81dd854621c46b784091ba1076e08b847b090224d20e8c0df044a072c5dd822282db1204465411798be1cfc3d786ad027a072c84a880b03b903de4e6802302ae311445c80f7139a23a480b895681ef04f44e688e9035603dc44f895708c611e44a7891b02da045c496416d873a3b0208bc0df017a162c18e81cd039242d46338779022e1d1c3f482bc81ef273447481ab01be07240ea82cd1c7a0cac39e8fb5208624b421f894f073a246c23f893c8047273406f81cd03960bf417b82f5102218a409b814901ee23a444f894f108e0b340ea802302da10fc21e416d8f1a1ca488c89448047037c07b8811113e07544e688e9059a07340e582f50292211c17e894f026e0b840e4838702da088c04381d10616220c21f882d0046370c422877f0f72076c6de91730545008e41681cd05c2078c40d802283c713ac06f82250392078c29d877f0df61ee42ac8f6b0b3e00bc12780e3198510fe231895683a306ac0e481cb0656384c6dd8e450e8a078c27586f10efe480c0b4416d85c203dc408889f039a072c17a8149108e0e1c06f81d5139a0724110816d1c2636ec68b81e31fce07420b6c0f71022227c0e681cb05ea05244238221070e037c0ea89cd11d20724185816d1b6e344c0b181d11c3a1b5c42587030dd238520b6c0f7139a07340e582f50292211c1708811113e08841c380df03aa07240f1853b00e61c3c36b816d03a220ec68a41d1898e135401a88330af6246c125808f103905b60e48d0b02ba353a07bc1cd03960bd40a481371022273406f84510dda075440f8829059a03dc0b68221039a072c17b869905ea05244e688290d5a0e1c17e8199102a074406f843f06661cf47da90431eb220d221fc1af0f6a1fca0e8c1cd0392072c7168e1d1b8620b429b8073096e359a0b6c2fd02da20f207bc9cd039a072c17a814908a22044376881f1052037c17e883d03aa04dc17b862905c2088c07b838702db20fc230879102da419207bc1cd0392072c07b88411a1503de414830d01be20f40e681c9039607444228035109a385c714806f1a6212d42c380f722a610fc3eb87190f25213601a81c90396078c03888151c3a212c70a86e9076245fa40ac815107921160e481cb1b6e078c6df41d1907a0724387877f0dae1bec422884b03a220546e141d1898e13540e4803503a220cc2bd88310b6211ac73048458efe1bec38786d7098e13540e48845006a1ba40e888331c9a16c42bd48458392072c6db8dbf108a36f2425c0110f6d21161d8803722b1207e40f8450908334546898d190a7601cc41dc4b71a0120ce06f82250392072c1d58573049e033c8cb809300e2385a416c2fd039a07240e58dc51c5e3884731882d1caa14ec03984b71ad1207e1878311103d008e17e82e109b2073401181c9039636dc7088e1d1c4613ac8b98e15007a03dc2088e1a905b004c26c84c709aa133c1e591e0903f273443981cd09ad1bb6443830f104511464e680df0dda075422846ed839a072c17a814905ee18a440882fd110e2254376882288a307246dd81cd1c4a114413f8d5e8ddb06ac237924310164282228c9cd05fa07340e582f70c520bd40a486ed1052208441e82cd102a114440dc5d50545205623388368ddb004c0e48dbb0396384c0e682f503320bdc34c862905fa0b844e684d9098e135426786ed1c8a2054720881911ae206c46191e11c7a0e247ac88c690370f241e68e3d1c76078c7e686e8903306ac850481585fa2052376c2fd0dda2056240846f125d1bb64e682fd039a072c17a85510446021c09b86ed11ae1ab48ef46ed839239044e682fd039a072c17a81490aa2088c3768087026e05a419d87b5814e1262376c0872486072c0e682f503320bdc34c80df0dda3ed43c490430f6a231c1c38f58902307340e481cb05ee0bd434b8f9a8b431684882480f8ffe208a0dcc1b9218d202e2a88c8e8fff07340e491668fef07240e58e1303e237223f4c2c706551f96166900d112d1f4616887cf839a07248064167859a21ba06fc0df0486059a324cd1b2356343a308c5f7058911663569137176a22cc17e894682cf037c12081668563072472d4167839a0ac413981670c210f8e22c81c907c646ba308c1cd139a17ce14f887287c707247594167856211640b383e288b3072428e91af03ee07f46e043e3856207240e6900d11360b342f94167839207348d1900d00ba037c0b383e3059a1ff47e3888e87c70c9c06f861102ce07340e58e911cee399422c82e3181a22aa158c2d7058e17cc06f861107c6059c0e4823f0562468432587cf0fa20b7432447d185ba21ca3e7c2710c92228412988868c9707340e48e2b1baa07cc7454649839a1ac4325870710021fec32487fc8e0f02e4894464b839a22ac447887b0c930bfc79e42b1858e037c0b3851d08b20b7432481af181a464405288ab111e21ec344868705fe094c158464981be059c46388c311ba2df423888ca8be7037c11f895307c6246406f861109aa059c00f83a50c96238c638847908be210c22b894a88b3037c0b38817101e116440243e381be08fc32480df02ce0f8c2f9881b1252254c471884301721acc308864b116a15e41808707010e42022f9c3e30c9217ca2fec4751195) (ReplayFast.packedGroup 6 0x37c40080b7104a06b42b88223010e045c11581d5110a04e43a286e101aa1fdc0f881f50616371c1688870827307340e483e51f19045e06f8801016e1c5c370834701a903de0e681cb0046404445080df049622d407b88a9020f15e40e840f78b0a06b423c8fd1182231c43ce81f7045901ce0ea80de804701cc09c80f7004627340838157188a045c12580df03a2154409d88a111c61614354816b08de3f54882416b819e0eac46e847b035a1b44379907d22f200cc649876a827707442a883ab0276317c39f87af0e7a1cb40d586ad0682037c0df88b312a611643188c61214616148b7846f0cba16fc29d91790a46147c366413b98be1cfc3d786ad068a11ec31881e2822f2734011810702ae3114039813901be23a40d5824b03a2256c2a8858522de149c481410780e604e44e6810711d2211c12581d103ae256c2a8894f12ae24f40d980df0b0a11747d34107827201cc01189cd039a041c62281d7049607442a8811711420c1c26b8872822f0c0c45888b308c2078a083c13900e6029c07b83870046273412581d10aa2045c0eb8107114222c4459862f03660bf485041078c62075c12581d10aa20044083813b2142116c1ed410781be238c46e88d7117a161435481070a4e168209dc0df0d5a06cc0b5895311f61d0c2c285270f62460a08bc9cd049607442a880df1052210c2c2883f03664022039c1390046273406f82250396093c1648573188a088c04380731052211c3f986ad016e06bc19887450dc20b9406a40738046037c11289cd049e04e416481cb0ae6088c0438c450b3e0eac07b833b00e6207405b8117027603543fb81d922f23d1c2ae413b939a23a40e686df0e860cac16382cf053e220a08bc0df00e6207405b802311722734474833b044a093c09c81cb0ae6088c043811701aa1b747d7843f0e3d045e16d8073939a008c09c8073100a045c06f8805016e228419d82250396093c2b98223010e035436e8faf02da47a208bc063117901ce4e6833b0046037c112824f02720b240e585730446021c62283ab01ee317c92187450dc2045c40080b701aa1fdc29d807322f23d2c108411798be1cf439687450dc21bc492189cd06760d0406f81bf022e04f463090a308f605940399179102e03b43b280b701aa018402f86c6827303dc01189cd098e13540e5813b11d2230c09c824b11c615ec2ab822301c60ac209cc9cd118623a406f82250396093c0e78c4511ba1aac0838139038e088a0e7c1c91c7e379c0f981f11d9633742d88c2d1d9a0ebc75c413b81ee008c09d89cd01be089412781cb098e13542bd8223014631140e789cd188a246c4548915106211ec08b41cf83923b3471f8de7076e07c469380e319b904ee07b80230496077409d82210b62073c359895683bb008c09d86ad004603dc12582210b62073e06f81c9039646841f1864b058e073c03881dd1b9637046f3822705c644a440041dd8c9607240e581dd03e6386471f90131ac507767658e71202636920e7c1c90c9104ee0e5824b0446021c875813b12ae073c14d81dc8277021c06f86ad0276077414d84771d8620320eec231202d076e0e481cb044616c486f40f7804603dc0ee81db12ae0c0c45941db83ba273462280df044a08a422d829b049e488c0a582fd0606076a17ec8b908c222c214dc45b139a3114164829b08be11dc4a782e982960afa14dc91b060622a2114c1dd039608a41258231044616c463882c707c508c635981b301be021c118830321ba2002118c0df21ba2072114c1dd139a037c112824f139a311426384d50396028c11185510af6075c0f1830305fe253c44183030c7641e43c987470f221f4444f41e38366037c45a85851f4d07764e68c4501be131c26a81cb11d2228446e86310d56041c0e382230aa204e4125857b11c616140eb88d720f23e3c3c741d78296122c911413981be08940e48805049e02dc0d885b1095a46847ef40f781ee008c4e6813911d220a445088dd03ae041e06f822508b6118423b88d71186052c164810683af273447486ab0c62037c11281c90396071c1118551226e1f8c39d907911ae052c0eb8e411bd2488c0f9824f0b623b4a0ebc551139a23a4245923104962ef440241c781be021c05181c7100904e607b8023027222e44238957202e415c39e845b03ae021c0bd41db929e117449e41d78d66127406f831d039a07240e581cf1bc6345c68e8d2103aa08a4174889f0c221a2a0e7c6b301be028c761881c827303dc01186ad02d61cfc3d78139039e021c0eb80ad014604ec23b8473121504ee06f813b116507660e48dec839f03dc356816b0e7e1ebc09c81cf03af20fc2398836839f1ab40b5873f0f5e1b3c09c416b839a07241969057058e1f9209cc6ad01ee008c06f81cb027219842a88223010e405c459883f014604ee5c18816827318c480b88b2820f44b412740f78046273406f81bf02ae311407b81db030e04f409d813911421fac4598c5f08f61d043a2873d0e7e1c8c3788fb50f5e05ac343862d0c5608c411781d503b2075c10888850e1e1c2c3e787d100121eac1638871039e176c083829a82d71ab40e681cb1032197c2a885d50446021c0ee816a83b727340118157188a03dc0ed87450fc6317c46e81e31f5e1e7c88341e38396228446e86310d563b5c405834483b71e944e6802302ae)) (q (ReplayFast.packedGroup 6 0x13c40e3410780e6037c0e481cb03aa384a05ec247003d02ee00c8429004501d60e681cb0046404403a8801017a092405d40bd839607340119011020e021c06f8075100202dc03988b5227602f2083c1cd0396008c8088075100201cc06f82230aa215c445a8585239a02f64e688a080eb07340e58023202222cc0e681cb0046404412388a1003201cc872901680533a040148d2280e701d4083801900e6028c01181cb044615e42a8824b019e073480880df1152075c48c82ff0b0a331437a887880eb00640118073022e115c08380a30396088c2a8824b048e073480884c700ea059c85380c1237215f45b683e3058e02f445a88e305fe220205eccc511ba02f446b416781be24a449289210b0a02f622f8fa680eb07340e580232022037c2c580bd00ea059c46e85d9128d059e00c80df039a07243578fa72196116c22f8de311ae225466282c7057901d606f88b512a601d44a540c181823d6208bc0130046072c00c80a3044615e426c84c709aa133c13b91e1091a488a083c0df00e6091c125810711c6060400c80a30396088c2a881c9022e1abc8658f4d110d045e039824711b9041e06f81b3022e1614083411780e6092c4a941078652060400c80730146008c0e582230aa2073480880df2196060406f918d0f863ed411783290366060c18e81cd039222cc44b82e702420b142fb90c481ef23744688b71119501ce083807301ee008c00f86b70032045c09d88870ae23e8c46b849f0286234406f81d502ce02dc18e811b22321cac0c581b111b9059e0e681c9058e403444382cb0be5045e07b81cd03920bfc08b82c7201a0b1c0e6829f02cd045e08380df016e045c7c687450dc2352c1cf808700ba076c00f4117820e037c011801f0396045c44b81d50ae2088c0438d4b027306bc36d86df1f6a1d0c3eb86830665045e07b82ff0fa221f2083c07301ee037c40282ff0ff6041c0ea87d10ff9041e0e681c9020e0b8c71541078392072c70c40f7803e09240e681cb00464044400801f0177228401181cd0396404405d86df0e8603dc7c688b281ef07340e482c7059a403444240bb8396008c06f85710446021c6a540738492007e4e680df044a093a00cc9cd003201cc41481cd0396008c80888dd03a2007c47180df0176088c04380f7014e1c942fe8bb081ef072c01181d10176088c06f8585105207240b590eb1822038c28e90de8177037c2c285510af205ac7d34019803e01cc0e681cb004640443c281d10d66006411185510af202ec08388428177037c18088b5022e22a200cc1cd0396008c80880730f0a007c05d80df010e0064180830b116a21c407b872504422ec422d825a81ef07340e580232022029c4548479015f0b346384019839a072c011901100e602ec00c882505c6037c0e681c903aa38aa00fc0bb00e600640e681cb0046404406f824904961c9400f8785015e209417181d5059a1e443a0873d0e523ed415786890fad02be06f830103aa0b343c887410e524464457401f8496072c0118571044643ac1d582490b3e02ec0398019039a404432880df003e072446e882911420b8c18281d51c5e36e42ae87b90f7e3d5438286e91c4e02bc1e78e291c5a118c8bc40bb80e607340e58023202202ec09c80f70492221c41488a1060a21cc16887cf110d04e605d89cd11b903de05d80f7139a238a07bc0bb03ba01cc00c81cd0396008c80880df0b0a03dc45082e3027205ac608851d0c9503de03981cd0396008c80887ff110a1ae407b41dd901e20a2083c0df0b0a154482640bb8396008c03981cd202202ec412882305fe1f4441040bb8396008c03981cd20220c0418588850fa221c2039c1cd0396008c808813b017601cc442882303ba221c35981070d6e15c41118087232a116c23186790c822252083c88700461fe4083888c83bb07340e5802320222214411813d03a2037c12382490ffa226c35790a5095a3a1c695845b112a22343208fd683af230c123880c80e707240398e3e83a306cc0d881ad1052091c3f940bb8276225c00c80df039a072c01190111166081c41f81d103ae08243f88651037e072411081d51c4a36ec722825704aa094c275887d017632f407190eb102e1ae41d588dd1efe0b342c48c0e817713ac06f81d5037e07fc0178f6b0df61bfc35f86f91ee202ec02485890bf2156463287190a0d075e06f81c903aa345a0e8c02301be072c04382230aa215e42b8891512a6023c2c28817048e41fc46e41c78eaa38ea0b6cf710d8d05ae4148479118504ee0e48f4c8033273400c40f790460c14437401981be08940e481cb003220a446e81ad01ee093c09c88e31186161423c8c111f4e14742a88dcd0446038c66640f78046037c0e58011049615c44028223010e30744638591238a22f40318ccc803303dc0e681cb0046404400c8301107e06cc359813b049615c43928223010e037c05b81c90396036c6e58e190dbe07bc3a18332827703dc00c830105fe208406f82250392072c12788430276154411180e31c3233340f88dca8277037c2c2883f0366331416687d1104500660e58dc90392384c06f8225098e133c00c824f03e62ebc7334139820e008a00cc24b0396006400887f700d2332a08bc5851d0503de0e681cb0046404445981cd0396008c808882501ee228406f8225049e07340e580232022) (ReplayFast.packedGroup 6 0x188611386268c2315847cf46078bfa1a5c43a45178a2e24422fec5ef04571ad433a41c783d608ac0e3819c8bd706642f545f98d2e1a3431345f782e205bc0ce45f58bb2355a2e5c5cb1d9d17ce75f8cdd06f63ae22f5c19102ed1796094812f033910b6115819c88571e843ce87870f1210ac2168685030a10ea2edc22f0665001e381803319fa1b5c00345d985160a3c70245cd8cb2195c79445cb852e36022e1c42904d5113e22783328b7316bc83543338a920ea2101ce031bfe19646f3413984060cca078c13901e10d2e190834b034516d66ff815f1a1d05460a8814d004d168604183a682730b340ea81388b3706448484595864604840ce458b97722f622c4d20f2389150e801854307b113c62788f60817b02f411e458780ae014c0ce457b83323ee413b859507e514f608085d3148d14ee29d853d1b5e10846c6453d882a105c6ca453b9b5636ca285c0810339141e3188309244902e605c8583218505e614b919a80b305e402c429b82f20a6a266c179099910be0bc842e89b705e47cc44d982f214f226bc1791ab913560bc8e9a89a705e47ad44b782f2491a25ac1790b35048e0bc812281f705e407d44a782f22fc2252c1790b9511be0bc85c288db05e48ea446b82f23cda026c1790099115e0bc91f488a305e4285443f82f216d2214c1790b99104e0bc910e881305e43ed43c182f23fd2160c1791d6d0aa60bc862083a305e40e841a782f2181a0d1c1790d4d06760bc81a6832b052c24690d682f306540bc8451033906560ce8bc5032a04cc30c8c8b084e13b401d8c2b0852068c350915d18ea30c460c82c107822e3c82082a917f505e60ce834d081205e41fb8bc5083a10fa0bcc409094a05e420585b9178a06742148fbf191505e60ce842902f231e42528c91178e13b42f2803b084e194463d8dd68813067430c8c7f09c610220cec19502f231e462580410f6e312c22b817918f2104c0ce44598996130c29744579896453c0ca445197be31fa0cac195034643845f38c2b171a18940ff8c7e88132f142148cf918ea2f746188c8b08123062221c233044510262768408887f10a45e28c8b18ea35ec625443d8af212520cec195033a05cc0bc8c790d361a4c2528b8488532f9c61c829117891026141902e87cb143c29743a38076375a1b3c36713e905e61d1817908b61a6c349912282f305e420483e5187510262528281081211742338a12881312941408a1108e6283a1f2c179094a0f945df8a0887cb129465343c18b7216f42df8ff7183505e61d1845b032a06740bc43a388b61a6c34984a5094e0e8c33c867717a60f045ee83e5032a0674626817487f72bf42308b0287470e8c25283e387c62d4c5ab846716950f966358c751732312a1f1c3e308e611745aa43e3969e11845a443e1868a2a221e0c3a3094a0f041edc3db08ea46621edc9fd08ba27e21d1c3a318d60eb462583db074631ac1da8c4d17490e8e5eb83a287b70e8c64283b318d50e8e25284a71f760e8c1ed8c57077e2e821edc3b907762eaa1e0c4a5078228244ff8465141d0f062528c5300e62d2a1cfc5dd0902197a0b5c75702d50d9e85989da868f2ee4137434595062a142358a9c867711dc80b432d8c8219ca194c6af0b4d016602c8c12863b1abc82f42fd82aa193482542ef80ba021c173c1b5200205ca172c48d02ed0b6e064802685ab3c0c1f88376859306c47f142c58486463a15ec3e106cd0ac63208674855f11ac2c186ca853714448e9410982121fb2009c0132151095e0098ae484ab004c9004231802643d2117c0132429053e009814e845b004c916422b8026432208ac013022908a600991e6844f004c8f742098026423a103c01323ed07d60098e9c83c7004c2f541dd80262f2a05fc013017d076e009912a83b3004c69c41d78026403a0e8c0131f95073e0098f50839b004c31e41c780263d020dfc0131e7d009e0098026837b004c26d41838b9e110c20841818d6e439a0b6c7131f39007e00f83d882d70aac5f581f717a9059e0cd83fa80eb06b403a41438d5a17d209dc58509a5045e19383c0821f0aac08741078762482207bc1b31f21022e0d7808a81e302e483640db85a6493a06bc6b3222903562e78d76819f0b540de40c38d6646ca05ec013044a037c06140bb8362035a03ac6ab1ff101ce23f846c80470bfc8a2401f87be122c1d440199c3207c466640118022116c03a8023003e1adc00c85711f4602f44a3863b0286092c40b824911ba06bc06f80b7017624540e58223010e01cc06d86db0f12073c21e4011802602f400f8023003202ec48a84d9099e131c26a86b70ae23e8c8f08073039e004205ec023003e1adc00c85711f46072c11180870492092c03980bd019e117c06a90171009035622f801f049201d403981b1202e03da067c07500e602ec011801f0d6e00642b88fa3049609240e58223010e02f431d8143093a167c32880df063a06fc40688c30fde02dc0d890570e8a1cf4370818b0e5a03547c482ef00c2017c0ec80f1040e05b42ae40bd81be235c40986b31d8500460398ec5098e00443aa8bda803f01cc0e48e3f00e6379c00c801f0146072c1118551019e02f403981ef03e604ec06f88871136161432340cf80ea037c0838207003e033c039801902ae073426381c90022028c05d81d51c4a36ec68b825322a6))))) (q (q (q (ReplayFast.packedGroup 6 0x36b420d8d9085f316bc1a54263805a1702130c199034a1e3a0aacbb904c615840aa82f904c21932055c0ab05cd224e0e6867488931504224450b9bf21572055c0a9013a06fc7f9407d80fa142a04fc0ab013e06fa448cfef1945223e35d80110bce17b40eb85b690ef0e1c33e474d8d5a1d32178c2f110ed223617c849091171aec008834b094d222675c8ec1075e3b322acc5370ab1221e877914b12c51fa618887e8910b14dc5d648839ee60d420f1c0110d6e078a440c07f033921fe8868bb91dc521f61218f0290f727e457c830115a515662758a4b1ed5129666d82971935102e252840a86a713a42ac8352848b124c349824490f319542e0480f901e3a5a43bc54b0c9d1a2e286868a886b10d4409460387e6032483942c38c060b0a439c59d019608f2199c07b066521c67548cd703fe3772437c58720e503e607c826c8e4b1c9474b486d950a2a1c164897890d72824589830115b51c2e14084730e1521a68a68b0290cf296c1818aa290c30bfc1868ad88623218457a831113b521966238047077a3202431c3df07b2111c199484b95b22c0c1808a02902f212c40b8b79162d2186186830b13e91926324837490bb2ca42308b2090b72bd4578846115dd216659b8c7115d5215e5638307164d06de0db8bb9092911261e4844890a744fc8b18a7c90a30d1c5ec427f9cf609fc6c0484f852644822e5c5cb1bcd212e8ba881680ef16dc7d08076876b0ed4400ce071be50ed66b5884b109d070640081c10769213e6b08d6a83c715c40f185b683e73c7c72b81f31bfd21360398a0882132ab458f8b1902122b1a425cd59234d1fde6b18da503e6355a1b9c3730b6d0da61b48a6313720c3c544436986d22c0c18889dc86d30c2c1b4469b8d3605ca325c64b1a5e0584681464b82c605746c746499fb60a6a31ec08507e107061dd9046832f37fc6d18f0d1cde0704791418f832e063a2bdc0ad0af5181614886e881f303e43fb453b8c9214ec212864a8a8b181431e83b7077a36221d0c54507411c6653c83dd14c109a661f84d1199d03f607e80f90e3209a21d3c545074d211e6f892331a1d152635a86268a8b15142a44845952a31c45334843888210321dacd2d076a3b7a420cddd101a3a5c7568f311af106de0db903690533bac4148f0e907f076434f483d952a2a5c8f88a6690772f348bd85990181195e22b8656906f12fc53a48358aea188240ec03d1039006e410801a90671a1c85048318d6a188233bc6b50ced198e1918662905b3b246a0815d1b4520a61d88d42904b159c301882396da13523acc75904dd150e26484c109a2150a410c4c9098214ba40fc47508e627d23abc0370ead207601a80391a0520661878abe902f274c506830313c1064e0c98172902b07741f948138f823d2c8bc418f831e05ca1a5c6bb06950e7e188839e821b1074086422d802208b2160c68f058117462759226892f109c24b44bd80863c5a25dc5c909790bee2e882fa882311041e184c1074e007426184108783074c1e0440189761002388c3410e21204651481d5155118461d58610901f3a8c755480d8bea44d2405cecf1d72109c6c047ff9d2e35e42138eac8ffb1ff43ff830d061e270a402cb0308f62772400cf0d1a820ec4774464b8832192c77a47ff94d20c444f347fd94262c9c1858aa28ff7174c7ab8f7c841340f410445599ee615623fbc0fd03391fce35d86268fe31fc43f98a69060a2b1a3f9cbd10616296a3f8c9e717a227523f7cb6715b60c0c58947ed8cf60ac4249436586ca294a011c02315951fae1808ad08d8f0454363408181020862324cf2d0c92406c29d47e5a2221f923f4c9b714c20c3c53e477389b626cc08b8d5124961dca3f2ce8f08e611d450147e388ee11e44f5454f8d56153c2564075861201d23edce3f1bce07c466e42c183921a5c30182c08d37052c34d47d18d3219e234dc19b02ce052434d47cf8c320a923c6c78d1bb636ec0fb8dea8f1b1e340fe81ef1c8516560f78be283b7165404181da82a30c840a847bf9e0648da34ad1d10d291ede7a48f6a8f6b07bc72447ab83a6079c1e0c2ab07811e3e14d868a8c1f1aec2d7860f06950df61be8cb08f1b38c40f98e9282a305442f245c3a362433a17dc2f301fa09ba0a6c2fb029a170c17b464d8c9a1dc20a7c14f0b411e1623d89ee8ee72bd45878aaf163a1dcc51a465d8266189a12fc25f0cb91de61ed8b53169611a44ff43dba00a0f6a3abc03b19fd1cae7ff8d0e8e4b377c753471f89f645922c9c593212d1c66190819c8e2f004400986748e271adc2db869919691a5634a86a50b6d1c2e22e8a108deb1a3c5d343a98106053c1d446f39e0a3bb41bc8f248ddb112c24a46dd95ce0b347a68ab08da32a146388a628d9f33cc0fd8e028d9b079c0f284bf23151b2e23c8c708d8f1adc33a45f58bea17662ec828d1b511a9e301908688d7400477e846a8343064c0d0813488d7143c23546a188f6445a34dc4d90c9d1a4e2528fee8d1701641ba46858b0e0792331c60303450b4e30082d310e9198635a84568cbb0b448434657878207aa325c4230a75192629d84271e59191e22e8473164518f66c98d9e8c0b340c68483af1a09180e3028603037918ee35a822501be182c25a80128a9315240d146178c16185c0d1462d9a6a34b41bc8d428c573ae476583791d7d) (q (ReplayFast.packedGroup 6 0xea424a81db8d3219d204ac06700ca03840088151048e029c46381bb1136025409181db22c210f41eb4095812a205c2bc86070966232204ac62b0129226e8a7835f097e41d47a691af0f7f0a94259453f82520d8c28887bf0a7e486c44d8161092a059c32e486f905221bc8d147f7a29e0d7c40c84bf20ea1fdc0fe91ae919b029c465c8c722d5073e30a860909b2073c43f85990cca10ba12bc5790a12095c7ed84d28cdf19c4337409591960252259c4b3059e0b2c55548cb95660b3457548c990d60f7413e40818102088a463c2df05ba187416b86250266090446488cb058e172c86f88c70e31232e36690de9193090416b8625026606ec12580a7031a2dd434290de85f70bec53748c79e062fd204ac095166d14be2748f750fc1131e26784c70a5d231665188019ad607bc40041678cda199c0b348ad915a3b2a461d185167d230686a89da917b0dec6cb455f89ce157c7b98f6691732f24676483ba2f620ec26484cf029d22de5d4823d10e6427213cc279183d229e2708e0b09ce3832270c4e509c2137c70747f78fee38048168f2684f338240f78e60822f09e46ea81171bcd21a6141802890c3218443446a19322264c230899687f71a8484643e187f611dc1f048a5852e341a44dc9cb13c22814504909b0f210d161a288a691031af47d244b58026089c25a43e187f6117c591434587c20d1422f8a9e907b20f4534487190e22a54551847d150921c64388a8108e62a22438c47108ee2a623f9c2270fe507ce0bd8161071a07ca0fbc1f71c0120a6438882919e207f46584829840207ec700472ba2ae1cac0fe882890ff487c30a860909b1119e440889b1546119c54e483599de37fc0ff8f1e8cdf159c3378834834341dc0d04255a1c609522b0c56110fd113e041844e8e2f1abc85241c78392071a235c2dd0f9d0af619f82bc83b706ec0ed41a1834211aa118c01104611c2e35a87168cbb1ad432e464d8c9a3a9a1c6c38d0e162292326c64d19dd22ae2bf85810df122064558a948697328c1a581f71ad520b664b81ff1a8505860b0882c8c7b18f443945a18b42220491a48a18836337a424ca8914c60c0c52b483d836225d2415c479109111fe0d88ffc8833413c4b08985060225b220bd07101cd0f360d286a51eb109860c88260878b039c10e84fb06b20f141e6856f05ba093c112841682130424589441788fe065a1f7c419084a105c6d043498332053c1f740c987e23c0c064416182c20d2240ccd571bfa107c702480588323c6420f8da2883336a478e84191e451fae0ff8f268fcf33b46fe81ff1e350ea60cc83f307511f8e6f381631a1d11fe2e5847e8a2314448bd42558022300412a427f9b1636941bf8ca082c305840b18d0684f309fc14882791ae11de63438fa688ff11fc45044ab89563af2232c27110a50f6e04e80a9004d0d9e52a8a61060226da15cc3db08ca1de215bc7e3100909f65338ac3060a2782064c3ef07da0324674427b84f609f46d44173833206440b94095812a2baa07cc2b7057203e40b3819c86130d9c3f5881905c20c241b342db95e62d0c18789f2822f09ec6ab402385b626cc08b80228f1f3b2c66e81ff1bcd0d9627983e485b7045c1b289b2818b031416d477394c627741828ac08b9f33d4222c1f11cb90fae17f89ce876b3c9c777837f19e90bee573830b13d90bce347882a81cf187416b82dd0b9e04cc16386250262039c192823f0c46172c41e82f317ea1f740f483b485e70b1c38c41e981aa09843c7844501f506de45a849a81cf273417981e90262189416b82dd0b9e04cc10e8221049e188c8da81b71f86039c5b7919f17ea440c1f5877285e727340f481310c4a0b5c16e85cf08b604cc10e8221049e46d40738b6f031a440c34288b9116d07a631285cf02660bcc0f48bf485e7173c33785790262189416b82dd08b604cc10e82c7139a21643f384dd11320bcc5db82fa91730bd444c84dd227232ba255c4ab1a5119a627991b883d300442ba85670cd219bc0f448b7858e0ed442c48b58fa620ba459c221105d07a60f490de916326344d3830f12cd209619185751049198e27791711ed507a63ee81e90cc522be64f880103fe0d2a179cc9f1ad607c440040f9833a0bcc07c48ad83fe33723f5c7eb15e922ae54c8461152522a68e58b1705fe2b7a450ca95137a11e423d8a810af22a6244dc45d08e62a7a42bc2ff15c1213611e824e8c97192c186c857061a0bfc571477987b621343bc464b90ce29a217acbb917b20bd22e7c21d044222840bd853b1136226426e85cf08ff11fc238847508e626e42bc89c688ff270c240847f154615e454245cf843a228429d889b11320bd426e822102f6273416388ab115231c44da8a530c960c244568a6d0af2298a17ac2f705ea173c7ab48ad869e2982454c8a90ff9226e168889b054522ae75d8d829153188c33b86990d3a190420544658ef2119423f8a0e914f0d1455148a59426119c50748a3a33a0bea450c2dd139a0b1c2e5889c913f190c26d489d94ce0f7454a489b8b1614ea44ccbd917723df217dc1e70d0a0bec1e04897811e03622d0c5410b4103f607e826a912b43e45d48872909f21cc3ee867c8fcf29cc5378a790fce29822c5c58b22d1172e2e5884f1c0a0a546ab488395fe2b544ff455b9106156a326c1fb040238221a5cdb52032) (ReplayFast.packedGroup 6 0x2caa0c8cb2f0d5e06c47e887a30f62450411f8a3682fb3134073402f805e00e465040c1897e0d7c0cf81b70b323d640cc83ed0a1a0304265817d01ce073c41b8221032217e41eb849503ea1dc20c8c19f02fa166406083ed0a2a3d640db80e7039e20dc28c850d04420f5c24a845b0322220402e80b10c2a3e143c6841921720b244eb41cf8b320fb428a850d079a133c2bc81cf0a9105f60cf8573033e16641f6850d0b663d64060817d036e066428c84cb048a07d47f78278848b16647ac819901820f340fa8244836f16640cf8f59033222ca0cfc59907da0db429083ef0b320fb4286836d06e6132425f85191eb2067c2678413058601740c881990162145406084cb22ca3e7c0fa8fef0572116c1358875036d0ae60ba827988a60ae413c43738d760dca135c26b04e621b2209c59901823d6416f83f102fa093a1f7c4bf06be0f621f4c5b101cd0c6e02486c3063509961db8f0e84c32f047998c8680ab2ea44398055116d06562cb8194846342fc12e81d0843f0c9418f814980ca093a091c037191903160329218813f268c80b898c8097027c0a481b500ca004481b8e5f02ee048c054840f037e135c06285612112124432190c11a92087c025822b0c3a166a062c011036a397c81b80a9037e135c0a48177013e048c20780c504ca08c41309221092109860a486b5091a190c2a6826084631a4434c859907d21cdc1038230813f06d400891030826027c81b42f98c1a0be21f5c2512049098613083ec81f310a407c43c1908e07f476a41db8d2e1a3c1e081da87a30fe422e842b2045078e09d81e306020faa0f1c3ef07a2212c00885ef0d6a0b7421985750ace078c28e862083c7078c4a6806513062b0435885510b461f343d2911b1105078e1f783d103c6212a12dc571082d04ee09d806512c904ee1f783d1109604ec0f1c57103c600442f786c6827727741f783d1109604ec16382cd154e17bc35a82d31e9a40ac8d48432827727744a689d107de0f44425813b0a4e27b209dc645181a27dc35a85ef0e861ec43a2873b0276168c4d6855107e2096c158838708b63fc44fe44338bde1ad43f643ef8ee60fbc4e882ff13710fbe180830b14ad0fae4ee8ac1060a298c1e8884b002217bc44183eb0bfa393c33b894d0aa2116c2ba8567044e0fbc28e8433208a2622219c82510460c9440882aa87df17bc16e854887d70f44425864115fa2bec4ee81ad15822dc443d43d187a242dc4ee43d1861e48a21ccd03f0e061b5c37d8f55006a14d4038839920c2025c2198c32875313ec1af431580ca4702173c04f0a4101a6032806884c7020c2f242158e720c520cdd0590c89065631f8214832702040ca819309fa0faa0c9c19509fa08b40b9818f0eaa003426b819302f619b4111819b0cce0044217823783b2427a0cdc5c908de3e4c11b909e832b172c07d819503263e5c0cd86b50815066e03391bf04c60654328815721d2066a131c8a709c213ac792419b8f1e1f9c0cd82631942325c67a8b9f19e5098e0178f6b0e021eb42ef87ea8337381465882631aad06568df9098810315e4838406780ce088430c80808147086c426408180ce028c054867b02de05c4008809d037e020207ac68f01e90206115869d009a189409a406780ce13cc26084bf0e16190c0ca80811845065603384f309ea3e5c8df82e7075213d42798223098212fc38586431e72021407d8f5902a619ec22d819b0c4a0a92033c2e7075208b40bd819502e6064c22d83d100ca46e40338223010a18640cdc51d01f60fd430885cb150e2a1453f8b7d12f1064e0cd819285cf13dc1f5914705ce186c8df916c87d702b4054875486d71b041b543d185ba17bc15243a98ae200441d480fb0b1a163c00943a9871214b435b8011071214ac30c889287131adc2db436789ee0f9213ccc1f1c7209e207ed07b15a103e607c80fc8697130c25f8b9c869304fc82442f18712415215dc6a90aae479214dc03718da42ba141ceed1dbe0ecc774426d8772243212ec6910fa1095e141825c845b123c0bd41f5801e005c03441f38ae2039a025c04b0199076e15d81e68377161c28b41a18d6a03ec44f822a813329e44db8a61013229da0c6c3d1079e19ea0a8c3ef1009053e21482f1034502562108da280cf208426384f30a12006c11384d480cb053c071814f00ce019404a81bb0459053e04a80a31195048e7c9888c81f71a440ed408184820202070c78b0a8a109c43440bf85360dd2050c36711820c2c1f5409b99ca37c204ac8c70246090404a809b21d204a40338065118e06ec12580e101c6179441d8011017e03ec24982b900223a9c6d18ee91e023c6420e80a11e3e20840a7834903821712050c1fd1bfd026e04d88c703760634437409b918e028404d801103e902561208095118e048e15585951851029e8a38d10812b06ec46680e10252004405f80fb118e025405391470c32068446240a7812a06ec46680e10252004405f80fb00ce01940a885e5014e231c3fb825703e6450c83a90970246409430084c909960ea413683d710ea12520f9c011014e0d2c304843d092a07ca21ec0a70af241442f385ed07b2059c40a8ad684af14445d4834b0c2a10bc324866720a1025646680e10252004405f806700ca05442f28247014e231c125853f012a451c22c88210c32187c12b83d907be))) (q (q (ReplayFast.packedGroup 6 0xd34250849d055a0f645a8401d803a010c63e401d84c631cc089834d1746127c24e84e3003a058c63b842302be121c617401d8226138c0038ba3003a31a4083837906fe31745c5861500a2035405f401d8792150461f801d19a5098e5d18113000e1074202877d0d921d943cb874f0fc2320c27c826504c619c41df83b118d23a242d88c7d0fbe1b9c5c58c5d00fe17841f3844884c7044c20e84050efa1e5c1a68ba3093e12740b1826284cb127c24e83ab072a31a41e48263a3fa31da089c0071892010c63e914f09a9010e30c80079912044c0038c49084e2f0a003c0071746010c1e7836109ee1362089c043000e2e8c08984bd1891044e0218c890226320c27380071746127c5f2803d04ca31cc1b983550e963d541318c690796133a1b9c26518e60ebc63483ab06e5099624f82651785010e6448113190631dc1cd804318920ee45f487990e9e0efe2788be4808731dc1cd8113190632240038ba300860d6c1d583c70f2a31a21cdcc89084a2f0a003c1131912320c1cd8c7717ca0efc5e1842502be0d5c14b8006873732240898c8317ca100c624839b1785100e2018c7301e21214634439b880631cc043849f09420d34213839b08822d6a242c4a3072e1dac38283571785100e2648c49080631a424284cd18ed12161df8484899b0f0c26d440389460e5c3b386c9080613345f244dba2da13668748c7d09ab2e2c269c1ff17c9132601b84c8899f11045a444cd872e1dac38284e70ded13261de87c8898f1d3c0af920a87372e8c6348c4909da109c1d883950ec630f20b1cba318ee0eec624411384422e8c61b8c890442131c644816320e22f9490387030ea21bec3bd829309de0874624839b080630f46038bc318e631a40898dd3182d0e6e7aa841b180e31cc1cd837318d1058e10e8221191241c45d18c0717ca30dc63b8c4900de13bc0b144c7875608745d18c0717ca30dc01a92070df61c0c7aa86d7072a33dc63483c918ed058e1dd842102c6048a1c9c3971e8e09e2131c3af072501fe03f8262839b07343eb42f38cde17bc1798874898732dc6fa44bba37a3e0a25bc8a914ce29641818a98896b33547ac446d9a7611b40e04417807e05bc026405980b20dc21c5c579082d08b611682df14560b1c1ee8a42845b28e4032897101be018c52181b1139a28ac1ee80d7230a0b3416787a31446287436f81211e9a180412f80d901ba2894797808701620c0c055817b089a291483b865d0d3e08b41c543a1834619041d04047a17e146c02344a7827a0bb2249c97b152e299c9208a8a88931134224921288ff04cc1e0d1af03ef07dc0f781fd1cb107de0fb8dc0837b0f048d64047808e06f21c4c047071108c6023823084c7011c131407d808e01f20d0c047034102fe02380be81f3011c07c414f808e053a237c04710fd11b602385a083d3011c0f4440b808e102a234c0470bed1186023869288a7011c34543a7808e0e9a1d0c047074111460238656889b011c2f2443f808e185a21ec0470d09071e02381c680b3011c02c4437808e1332217c047085d10ce02384da885b011c26c4429808e1352209c04709a5104602384b68813011c2534407808e11ba1f7c04708d90136023804c87db011c22843e9808e10fa1e6c04708110aa602382a883a3011c0e841a7808e069a0d1c04703450676023819c876708ec84b438d80a21482140c38d1ca20a0464e8b62875b11ec0d691071f6247a20b5c42302d50e8e023807d04310ce603c85f8864b190c2fe4323864208842b8857311690c86110817a81cf4544073431f808e16bc44542b780ca2622155c047036a10b2150c2b715fd09b61ce83f484d30a541de865506710966148803904b1087e1368f11075a3c820d2c59121f2180a0b5c4211b51011e0d2821f02d61a54023426181121afa0d2cbe3008e01041d9416b97c60aac0b581f1171105ae8a3804681e30f0c1344047808e0e8c5f140479712011c0998c28808f011c163816a808f2f8c023861b17f1011e0238c4705560c8435281a506460c9418f8261101a0ecc032821f0b62088c8c78f9f07b23d6462788111ed207d43ac82a114fe25e452680f114350ece1d18b8884c3311c1f4886504c10e8e0f882aa808f021c023438b82ce1f4a1c4c4f903ae10ba13bc3b704ed0216220808486fb03ec1c4437390860074906436d884e0e8a13bc53500e21c2485e922a828b0514226924904ed0ce619c84b90abd044e0ae803301da16fc17186e502250d7e2748122869322f4650433989ce178c81887e0812b1dfc38d85bf16f500be04a8d8a805b00bc6ab802d196107361598714837b06f40e684d90cf10bee3d68ef885930ad425d426988221d54006800f04d108de11b8f0f075e3bac25e8f0f07663c7a161c48d17b10ae608082b50ba62142132c70d080d08de1328d428397072c11b427989d20e2a135c469069106ee35181ba832315e40c8425b80a63eaa123c1b300ca11fa122c1b10e2d073e274855a829b0c840a641b98c5e118421b41b790c2212205dc08701750666700837d1bed064612d8199032223bc2ba8567036e20c403382a505f506de35a819111de15c42ba85670cca12d40a4419f8d6a12d4418419983222b9c8c28b2e8323092412389990aa22cc420b81910442116c597819913da0ce40dc8b3308c22cb20cccb2f08ea) (ReplayFast.packedGroup 6 0x28c406c86db0ede378458585911f424714033846b0c963372082c0131f06045425d40e181c229a40da82dd029600a4032801102ee105c05540e18296012c0da827101c20b9432540e184e2052c0da8177091a2c4c59385dd0212038439881048213012c5638029036a04245568f4d05ce3bf2084c271054e094c1658e9522b639d2082c04b158e052c0da8177091a2c9c3188b130bba116c138806513260b1c16b80e1155a1c9c1a287af030a197c7f286810d062c9412181cd1461038602582c705ae2ab40ea8b18805300a453482dd105e063c0148a691fe6032408280e1029605ec22d81b5206e004430485f10bd218540849025107e053c1114105805229a4152802905ba29a2070cb13005229a40bd819301c20a8c1618067054a04cc45740e1805217bc534402982e6004c41781b5206e2c4c0b9817b091e2bfc0c9830d00ce09c4866810504f6038465181f7026600a413382b5004100a66b9802881c309c40a287fb01c207cc6e7430d82f6123c6c08013061a0a5c2138de4861b12ac0a2900682e720bc0a5817b08b606d4866903716262c9c2ee830d04e22c7c0848b19081a40941fc8c351da102ee05880bb02e50c1687b830485070a0c767423d8162061c7c3823c86372bd48c28b40860b29ac1818a5c85832c4c1668aba84bf0c1419d41f78ae20e2a0e4c3b7073104be19f831a821f355c0fe8da4819304cc0978881075203240998011021e15942b68221034a1fca087c1c90cd2043c5d481f68393043c03281f5026603240e491a908b2143c7f78f4d10021efa0e4c0c90266203408780651ed20174110824f054a43e40e481670756178439541c994f629844bb8a7114f21ac463141679f662ff477b81fd1e663baa087c221075204cc6bc80c9021e0eac066410f875204cc6bc80651ed20324066872522ae37747568541187e0dca066cead1d2e3ccc6ee40c98c3204cc1e0804f09f204cc0e4835b025e019430c914f05ce07d430a860917523fbc4e682290d36032424d810f08aa058406d8725142a0c2440b8fb303fa0e22064c12f09f2013c09981c906b60b9c30a86090452186421783390d3610b40328ba91ed2453c12f83c90192059c22680cd02ce08e4226425f80ca3da4173804f07ae097c227844d0472033212fc39d21f2193c12f81e48393072426582c103d50e261c48db11b2210546d643899de6108c48442c189a21724353410f8c3213e423781330736074c2c9856505821aec1c4810f0c9e0ce412f824322850e6e30c847e872b058423680da8713004421787f286f3155c23e883320110dd623b90aa86b7010c674432f82f60d6a0ead08514d107360ea81cc81c7038c7b49126850b0a2c1428d8085f3081419742a9880e01e2117c5470a960aa20d2c6bb00ca07d429685b908c2004417c852b22f6189430c8f69228e08bc0d28f4d082209946bc8ddd1d5a0dce3e58ea4845f14ac296860d07d208bc21b85b10c32176c43183d309220f8c29d85c51e010d8640e87571be1020e897808303390d6e0b080da86b30b9c7f943458c62094c18382ec867704f487f42899e06144c1f942298cca08a2143c34d07bd098612381a913cd041614482871b5100ce019810504c10c86790815105590c662e58e051aae380c6f388791bf9041e0838792855b3b2478c8dff1e4616f415642b386b212fc1ad800b06e90ab677c87d50e0a1eec1ab8ca485073b343298ec884cb09940f78dd51be2381424b8d5684cb38ac7248d63092e3972114c66b0345071e0e385d90949071e6568c211931016e28c805b038d076679086551e45075e181833a803b004409d8549003a03d209dc0110b621b1a06dc0db058e27fc03282d705ba0b7c4e489b913ba1e443a089fb0e52141484181d9135a075c4e840db93fe08a4500826513ba27ec14180db139217ec16687910e821cf43948fb522323e2c0e989ad10e6084c09d8e9081b727fc13289dd02420ab416789b901b604ec8c242ad845228044ff826513ba019407b8964850708a450089ff00ca25940d886af13ee02e44f641d9845228044fb858313fe25940d8811b0bf60b343c880a503b21d040fc82b284cb27fc1148a0100ca25940d886af047e26b485291bb0fca3f82114c24913da2774125896513fe090c4d680630989007611485630ad6132c00e883084c7089c21441d992ca2804358870713ed075e109887303a644644fd41cb8362217a0b3c1670dd906de0db864b068a0f8422f847710ad01160548044832b087c141418b89da33ea0b1c5ed0bce07643304147889a011206fc27f1eca0a448cf4013802619c419040d58022075a021c22501be0762009c04b0bda179c009817b0cce20bc0a3842f0396088a009c04305ce004c063c0110155010e00980670781004e30d860b0d6a3e8c008806502c602a404e80ad0086086c0df83a72432065431d80130cce031c06a4163836a0194305818f02c648641e683a30445058e30586b50022179c2f681d90346199c0bd4007800e0c62089c0070315041e00386ee81ab17ac15540bf817e2d044f88481166d02fe40f87851671010e110888e803b19941c44007800e2e2c00e804300a30b9c23f4007800e134c30c8c7c803b2f0c5d18113006e127c24e801d19060ef40288c770846131c5244051803a320c003826318e62e8c08983bd0b8e)) (q (ReplayFast.packedGroup 6 0x48416b8358820706bc89e8b5c8113122c2b7407381162b6c4e68b130156282482e873d0e5a01cc54a808903262d9a044c0ab13462734589808b15b62824435905d0e7a1cb40398a950206023c0bb816515760fac50489a3015627340458adb10d601cc081808f02ee15e435a8011162641743a2873d0e5a1d0c3d88a9502ca2aec0448777027a24cc49b82ed1f1218a434386350c722d7c22b832d040e058c5ac8a4120fe054c26f90f082cb04f41a2910116ce2d7c2bc8489032d040e54a8b1320ba1cf439687450de204f44d181af02d2116c0c98b6702062aec12f81970d0e15448044103a0ba1cf43968a950e8a1bc409e81af02ca040c3708933126e409412882ed05d618e40c741978d6a097c3148678832704f4630834502ab09440aa4073939a2c4c055808b15b6268c504905d0e7a1cb43a286e10de204f443581af126624dc0398b670c62428c63082510326059407682a30baa1d342a9818e832728240458adb139a2c4c05589a320ba1cf4396807316ce3184128863110d606bc0c9881b0e99064e0438a0901162b6c4e68b130156417439e872d00e62d9c17c90a2831f1ac489d8ec301b202cc05a820f1ea643b20aad025157501ce4e68b130156022c56d89a31412417439e872d0e8a1bc409e886b0d6a17bc03981770bde04f42bc85fd0c52063c1764073a266116c908807281172cdc05589cd16261ac44d181af0116149c05c8063045a2d640c281d302720b3c1668a95249a2aea055c9cd162a02ac54b82cf032502ae0db8b650156282c0aa908b16d1055616e8b6507ba0b340aa8abc815701944d289cd162a06bc0de8b690d5a2d940cb845b095a1ea43a380ab1f1906f60328024832f065c0dbc9cd1629065e03289a516ca06c40da86b30ade05dc1748b6108be12b43d4874700ca269487d8add032e47220cfc0ad21b5065e1808a0b0156064e1ee8b64831f0944151415580ca1ae40aa824e82fb0bcc30341558bde001416940ab939a2c540328327049e004416382cd157a02ac7a680c905ce110a0a9c67f0d0e169a084c0a7021104b64e189bd08ba2702073c2b51145029e03280a702fa039c0bd81610c3a0f142e5823f05b226dc4d489c512be09344e141279bf607fc78740a78646088410e82490ae615c40aa8127025a1c7c053832f072a28545dc810585ba008a053c573064615c424d40a39fc21e8c36f81b11f2a08045be405b858e071c2ec84c3051e35541bd8d52800b009404080fb045619ec32186b50562028c07a8459047e194440682a5000a468c0fa80a70306102402d8265113900161d5823f044a0d9c11982390446021c1e582e71eb20b54082880b01423c1c77f8e6b1e8a00142e84105937a299c52c83010925028e8b6823f02a643e45cb80a30a1e08cc11190e3180207ac15284092049028e00781050145054e0cb81528147028c7cf81e30dba3a42051c00f0b36028a082c5f303c6387c4074081804a1ad408286692352142441085ff0a1e0fb42148643019246ec1278579043a08840408e530382078c2f98190820b46ec008824f0ace15d44188665033d0096008818f004a03240554025831e041400980250789063e012818f058e004c35a806703d9063e0c7845b002606dc152880d108a064c3ff41b78026172c3128133031e1234247845b00261ad416e802d02ae194407d81931f82211438c86d104fe0ed41a785c108163b9a0c7c0130cf504160088067020a004c0c785ad06f9063e0c79204820b00441918104832f2ea431e418f8ad6158c1314185842621ca0bbc9cd15f22cac03289a100c606bc5a586b302ee090c5a6852701722d1487c83631cf905de5958063098a08b20aac5b10ae641c42b981770b66090c0c282d10ae20c8c12481310256055486f878f0b5a08840ed818f1f0a0e520aac243093205540c78caf0f56112c21e418f8612059c43e90de82ef0614168824302ed061612483230ae615c4121818505ae437c1bb86cd0f1e059c3f4418584860b5c0bbd0df00a70794029828881f30a7429e40e981f200ec375810b01d21ecc3758003083a1c143748dfc81f31c143758003084e1ba4702404d8196135a007c0c9139a05dc27a84c101f200fc0078c2d00ca093c18a90f901c63ea4444806501f2019c1278225007e086c02581b5009a105c235814b036e065a0bbc0f9007e019410d824f05ce07d483580bc81f3032490d800f00ca30b47cf88211ed20e9487c87f4819b0cd407c400f801e30b40328619026611640fa8069101a3fbc02782a500b62a02007c1770c320a940bb80cd0c3217d422c800f1fde187c006800b185a019402e851d150a2a1c4bc8a810d5e06c463185ab00b6054453f857d0a1e096c25a845082ef0b1c066c0cd0c4a35e2066cc2d0c4a18640664015801600540ef820882e705cc31641679dee05dc7d98bf500ca3bdc0a78fc501921bcc0fa8173037a07f47758d431702059c621841d1e3e3c6c2e38ccf03923c3a0bbc14f1f8a0a2c7d9417380a22fd20a7c13317e905160b88416821320a41f291a281c30dbc1b884cb206902a6489889680b7200444840298052021c0328993036a038458f8af102122c9403180d90db61dbc72f80ad01522bfc1788b0b049e18f4065805b21f1042657880651326018c01482210d76038458f804b010e02b4054824315fe) (ReplayFast.packedGroup 6 0x34940fd8c97001e0eac7998d06804b0094687408f8c3200966a1882d03fa04cc692400580ca0c9c59f800514f6023c4f9804b004a11945a180cf202d023e59f830b202e11d40554005864e001404789f311860c0416d8acf03220c92047cb3f00ca012c0128acf16860c0c8c24005967e019400289f30096009456781d71685001616e86b300ca26741938157011e1fe423c82db01e617bc05b8093000a28ea0adc1ab1011056605380c90b6220a2093c0a72345001e0328006803f150c00f4053a1f2014a087c1b508a5042e1a68008821318647024107884e106c6d040ff8caa04f2039c0731e0d03c61da842704fd03be70284271aad03b6462840f04c903ae6ce8c3f1b4503966f38d571c06372c70286550a6e109c1a940d3869a3f0427484e30c323c92068c7790a9d033e23980aa812700440be405987de016407f8182809314d4280833f09be1be4024833f1eaa1afc20085bb23f502462e681d8809f137c701403981da0592004c0270012013c0138009228e11fa005c10f1af100260058027001220a48d1824306cd00260058027007202446fe80090c3238140538e031aae476c6878de702ba09dc32a8dfb01e237fc33d817b084a2832048c0090c32029c70183f71c0a056c6f3406f8c32172a004ccb1005a089486f82331b96024c00480cf1bfa09c408b834b06ba0eac1e783c71bfe10d46fd40099b9607140538e031aae343c620806f0e1e1b5c0678dfd068603bc004805f012205746f340cf84e214f408b4093a1be08cc6e581c51c0232c40538e031aae00b411280cf1a1e3104037870f19fa024c0688dfd01ca034c07682b91ba9034e36b8cfd01a60022072d0df067e0d046fb8dfb1f7a03c46ea85b50415034e687805f021626c42da80f11bf50346658834301de002402482b31bed024e6878c410efe1ee438786d700de071426f8be107563de404991590a3e034c02f80d102b2057c2da83c31bf60d044098711001218cc07580ef020e10ea067cdcb014e380c70084df21320f3c1e38dff1bf61f043bf87b904063d7201cc02d0016009c312805721be08cc112803880af32840ff8da4807300e405380690a6e13ac86f8057019e33d40728f6b0df61dfc3c7820d05c60b8466882b5172503961488cdc819f029c03481ff1e4e033c1488eca819f13f42758f6b1f9e1bec416877f0f823cd40934069a0c63c9202bc3570dfe3dc414b85371f9e20b43c787090756426201cce7103fe333200bcca1001b355c0f88d628017009c0348039002e003486f800b097e0b5c0f3400b802e003486f80a71e9e002c67481e5019e48140a4400d80ae00348ec40578022005c11782190c1e031200bd1a310522ddc7f58619002e015c1528367245e180418f403980d2009c0728039020318644144039a34620a48398feb00ae040408480391d0a3a42084c6cf1d55040627b85b1021100e607382a50b9600b427381011942333465885370f3600e43808cd10f5a226445c410181ce0a942e58829005a04040ad8899245d056e6ab84e7005a37f440c8b73173e0ab425e8d0e820319542738f6b03f61bfc7328f71244e0eac8b640e79c0a33d40fd8eac81cb01a401380e5014e476c11140e5814e437c08082b5192a079c00b84bf09960b24137834704460394346910d06ba0f3c0c6858b05020c82072c105056a144c05380e70b6e03941274105856a0cd419b88a2820301943c780a70446273412791bd0e260bdc08280ad213101a6013914708fe013e020804f00d1009e6f880271cd2025477581ff03fa3ac46718e9704660b5c8a140958c323bbc6f880951d2e0a340138e69043a086c75c81011dd902560538eed012a186477780271cd237c410d8eb9020334b41b086550cc612e42de90611dce0eac7cf80851a75025630c8eef1be20a5c6c54027812a009c77680a71d2e37c40f781fd1c920d9477540959be2009c77680a71d2e16c40ba40398b7e1c7404a90ac804f37c40138ce3007207ec74b40399b1600e4775802719c607fc6f84039858e05a429b8df109d6147430c8eef052e0d5c37d87010dfe1dfc39c8f71041a3ae432a91f904b20c4c2c2815b0149009e0998df11b1600e40b4853709d63a5c1458f6b0df61dfc8aa82111a5a01ac0c78011007e37c46c580391d2e0a2c7b586fb0e363bbc0d382571dce39fc0808027009e1ed20b4c2e102d2064c0cb81a71dce0a947be41a79be23bbc3e58d8a832f362c0c98eef02d20b840cb8ee71efa0b448b441979be20d5c38087ad17923ae20c9c16905c218642e4818f1d2e0a745468eb0831f37c430c817583fa3baa0b4ce7f05c63ae20b2c06f21da31020b1c42704d1050e82a87751fc104f627587b6827706bc0d5896a823709040024113820614b42dc41038276022e0088115034d01ce2138348800f01cc0128103139a2c4c4d1808b15b62d9c0a1873d0e5a1d1437087410e5218c43f7807301561ac40d7831705ba04f455d8b5d023617ec003857d0b0a08b40b18113047a074c160911882c7050c3a286e1035e061c5bf82ef01b9040e4e68b131346022c56d8b6702861cfc3d7873d0e5a1d1437087ef00e606bc0558a95036a040c09e8abb068a440409b8b5f02ea116c245914902ed04f6812812105ae09447f9912500ba44c2081c073152a022c56d89cd13462c4c0818abb1e9a)))) (q (q (ReplayFast.packedGroup 6 0x252007c0430291002e30c8133228e009c819880d0006003c1d580c9012611647e08fef001a002a03ec00319de003c78f401f846a01f4234801e80af06bc02b404784ba011a032c065027502060328080828b0194130401180220f6a023c011008d04f600882aa813f019404f4115802208c2089c0650d410446032883c821b0194443410980ca1062083c065035103fe008811481f3004411340f380220772077c01103a103b6032880681d7019440140e980ca25ea073c06512e50396032897e819f01944ba40a180ca25da04ec06512f9026e0328980813301944b7409780ca262a048c0651335023e0328986810b01944cf407b80ca259a03bc065131901ae032899480d301944af406780ca258a02bc06512d1013e032898e809301944c9404580ca265a01ec065132100ee9108308805701940154035843a2262018c3d506660f7a017c0a109ba0262016c1b115e100164e6800515e500ae0ac87f4803301243694017807e0e342c4400d820e444a005c35517021d4c7028d571bfa1bac0884003801a002c04780031aae086c01d400d8016023c016800300120d3407185cb07562e04173813301da2102005c00d0436090c0168009069a056400b800b1b4e3ca40be81788017002401685cb0436005c37486ff1ee240cc1a6859f04f2002c00c8d810fb605e443e85f28017090c016802b00163c8c0738f130b9e076c03d83cb19aa0fa200cc0090dd21bfc7b887010f5a0d340ac802d1f82167c32a91f9019e22842ae85310a6e109c0178e6d172a367200bc02d0b960024819801700160564125859f1c0a380c6f38cb101ca195408991c2802f09240048159005a000c005824b0b3e005c3ed800d04360064658803101ca03bc089806311610066006821b002e1f6c0ac8e5b04e200b4004859f007a00642e7853701fd005e121802d0016143c66c81e68007002c30c8159001a027405680090056092c2cf85cb00061ba437f8f71002e3c8c794816f02e209e47898cd5082e002c07385cf03760fa200bc0090b96000c374870319fa055c01a801723fe360201ac00902b2172c00186e90e0633f40ab91ff1b4d005e0048159001a172c00186e90dfe3dc438087ad069a3f04819809d015a00ac2cf80ff0caa033c29888a10aba109c0758da08007056400185cb0012002c0338e051c06379c077865515310036004800b02b2009430c80171c0a380c6f381631aad000e0058619054609c415280090266000c0278cb1194233d42138034800700241a68133008a002c0ab802b0022000c0778017013a06fc00684271e46015c2e7400d8056002c6d1800d00af3614234400384860024819834d02b23f04015859f000637fc70183191766374c6fd4003801240cc1a681590b3e1ba46bf870302fa33f40018d81019e36a201ac15700121ba43818cfd000600ac1258da3028a3282015c02b001100b630c800a805700d4016803d0056002c0ac859f1b02369c32c850b0c3205aa01ac02d0056002c62182910b960a1430d8e90805b00ac22d81590b3e380c10190331aae108c285402b82b200241dc8e0302b200241dc8ecd08b6087c1a683ab0056002c12186191e5210841498d7f02fa0e34071857b057d00ae0128085004a023c015800b0c3200b40348e04805700d40158cb0805b056422d800b0c3200b403580570db21d4c0c5800880d701a43f1405780ae05641118243004a45dc04b806b01220b840348de7042a01da048c1590b3e0b1410c8dfb1e2214c409e4077804a05642cf87010f7a481c7bb8e0280af01bc005403b8016023c0ac91470496372c01d83ab04aa026a01dc1591c06009c01d800b0b3e221421381088017002c7008ecb00ae0a446d2405780160564792800900ae39c42cf8e01007a156411183ab00ee08da02bc00b1c02086c034404f811e005c658402d81220a0a005c243005a01a4027851d00ae04cc0054057809e00b428e8056809f00b40fe80f301d20a441c6804e81d304cc748404f801200b41a680870a3a05cc079815f02b2013c2cf86e901d21bf2079c009069a00b40ff851d02b2021c027859f21be1e3c781860502e633ac37e850101d31b142944069802e0022016c02d004a14740478cb100d205640278de71aae0574004923302c60dfc74681f91c0a1d4c6e08829021a03a46fe80f9022d00b601680090a3a0d34601838d1ec900b628e802d196201a410d8dcb0a6e056437a859f01e6009c819814e81e704cc079402d8012147402e802d00d2086c6e5853702b2167c1a6814f839e0eac04d807780f61aec03b406982b2380c0fe81591d5604cc0ac9062802f0094047824302b20d3400b882921be01a402b8f03077a053c62782910f1d005e00b81750c320564012816902f2369a0b4c3bd02d1005e0ba834d011e090c0ac802502fa0ef479983491e06005a0becf451e06396a0bac619069a023c121815919ea48e40b48f071e0611120b4c5cb189d023e0d28133011d059601283bd0011057e27f90750a05013e272804e81e71aec688408f82b20f041d99204810b0eec0044025804a351c0478d0e804b343c45285d5004a05646a2859f00120d341b08d0f1a4e3dec32a80ff019e1bfc29a853708421db47b88d371a3e35042ae83ab0109033e7bd80ff0e0212e417d409380ca07d2012cd0f0012009430c86251a8e) (q (ReplayFast.packedGroup 6 0x29447a681d3014e287c2c18a8f01961a1c30082c7002a40941288121015a003409e84d7107201040a38a5b0c9604dc176404d813a003c052801b059a29447a681d3014e287c09081af0d621cf43e1905b0b4e160c0068a8f0ffa013443340a78d62161442a87d7040205b2052c0af001e027453c80c30a4e0b7c00d807300421ac40d7819b0e0e02944e18139010e2a3c34381d3014e0614102872f14b502be0578cd7018702740318a78815f2a546bc8009069a29e400784270126149c0058eb50f6635f2053c0a70445008e00689cd0045021603180e4805f2d04008c01113ea02fc0578b3d139a0c6c3f48309005e0bf455b4011939a2cec59c8085000a06c40258ad116e22cf40a58f810f521d1c57a8f8d058e0afc417801108b6021c02e8d0c815f021400280c3015e28f2061c6af0f023a1a057c13f08c6001435780850362030c057923c8187021400286af1d0e1e8c3d886df120a240434386370c66054c2d284df0a3e08fc7bf8af50d96080444b40af870e021400286af1d0e1e8c3d886df0f3a1e243b7872d02ae2cec13580af0cfa2cd400482f121a647941c7852e815f015411f820504260c2407e402f815e2bd2001c003005d0016001800480cb000c03240ab800602aa060c003060902d6001885c8153000c06140a180062c6a04fc003138902460018a328117000c586406b800601aa041c00313d102060018b2480ff000c564407d80062c8203dc003154901e600188e080b3000c5944057801a0da2029c4790151011e05a80dc805300a44f34031a1b600d2017cc270291007615b8ae700c600c4001802f14522c0457f8ae7056e003458186ab0362149c05c802115ee43e400e8cf12002043a018c00316022b9c15b800d0542018c293849b00f900be1128072803b01cc57f8b0115ce017415b81b10039006e00d8a60802306d409a811f023a004200dc0cf00c6000c0678a690222006c5328a6b012a02dc50c801da3da1f1200dca690036318c067401b8d5600345364017800e1ad43394013800e1ad41968176801f000c550400d800e0034007801d0102181c4e6811b0291003e16e800d800e053c07d800d029e003c003822b139a19ec35a82b10c8603d40de8149002619742fc82d7034217e416b812b0262042c00b83cb0106218c02990de802f04c416389cd0292042c22d83f109ba00bc02c88448027001c312811a801f001c35a81bd003500360818180800f18644e6861d0056003400785ed0d6a19e400b800f00561ad433c86410c8617b408a825d002617bc03c861d001a001c2f38047027610cc139878f106a1fc423a812c802f2fbc654400d801a10bc32086090452453c00780130d6a005c01883a1032a038c1974017801a10bc32085ed0c1203bc114914f001e1ad4060807f074e005c1ef400d801e17bc2f685e701e6003412e400f8cce179c2f689cd001e10ba013c0270079003e06a800e800f17b42f780130d6a273402b8091000e022c03d80e104f9022e02b86b5000e17bc4e6843f08ae12cc748407b81c20282003c5ef0bda179c079800d00ae1ad404589cd0bce17b402180d5015608b400980c500f600d4003809f0d5e429418e407b818a2734009807b13c2338450440c58bce17b406a80ab008608b44e68013018a01ec4f081af0d6242ec50440c5939a179c2f6804301aa02ac1168091061601dc06280068123015c4e685e70bda17bc00986b5137a299c048830114b20384079800d0cf2116c06b40e188ae068c0a6821701f1035e54a80e90086035411680ab018b091418e4091939a17bc53380e900ae1ad40158a9519c2022e22d867880f3179c2f680d50116060202bc5ef00ae2a544e685ef00ae299c00989bd0c8629641808641152603a42318ce080af190c4e685ef0026015c050827c80af2734009803500f21cb439e87330f4a190402b80ab000e416c03b85c31fc101e63208643139a17bc00980c50c82190c31485ef002601e413e8ac3162202447c483eb155503165af8adb0fe244040aa8f8881430bfc18589d28123097c8808a0680af03fc02b407981ae1ea43a385ef00261acc1ee82cf137a056c52c402d835e00b2039c0030291015e0ac91bc8037006c3f6404f81222cdc07b8aea8043008431280030216059c0628055043605ea010c13305ba0b1c0da845b0c3a0b5c08586250c46059c3ee81e9004221141da827f052a467a015c14f005603240538829014e1f3a01ac107048e015c0a2402b8056029c027801b001a15a42bb80f90c4e1af401a8073175243e2039c02b014e006c2b4857701f2013c31386bd02b900d60ac8034809f006c0ac89cd001a15dc1f2803582920874439402b801a00d42ce802a806b1854154402787f2013a006c2210192003401385cb0141009e0538100801b049c053800d101a18642e480df20e215e403c400d801a05840bd80a70202049c4de803502a1003609381c30b96454401380e1001a01cc07840e182b202ac545858308b615446288a9480e703840394059804e003402c816700e7002c0394127814e0324080815f0192049a0afc159014e0ddc13a810b01420d940b340a182b2154400280a114f2072c538415d82b205220a7c579003504ee0f08148812b1c848f1401b82b2006c05380808037029c00d80c91051006e0ac801a80a71f74029407380e6) (ReplayFast.packedGroup 6 0x6c4031802d01ba0ec40c39064804b46042ab83bd005a0112000c01102ae000c01483ab000202d4089864723c6149c03187a10f4602543ae86df0f6202cc1c2802d06be4602000c3ab0022055c0018029015212a43d087a30eba1e1c36f87b1000201f4591803d11aa236429380390362018c05c8047005a16ac04a87c5070a1a242c080b3006e048c85786d50da604641b54001805202a4254879d0f1200ac000817f0362042c02280ad00f64192000c3ab0022055c00080ad004900b603180d8800300a405484a90f461b7c3ce87890f421d74000806b00b2018c3178f9501ba022c0588187016e02cc91e843b01220e1c2ce83f506c60e0c1c085250726048c20d854e800300a405484a90f461ec43ce87890a4e46042d58583005a03b40758045000200e43698f5511560e5c0dc83fd00ed00b629385ab0afe160c25487a30f62054c3d0875d00c602541c28187016648f48578613170d00460ab8003005202a4015808f005a004442d8aef0c5e00c41d580ad006500e629185550b4500ce004802501a60a6c0368071247900c642d8005005600742ab84911e41000e014802b0062000c0d88063000a0044019815700962afc3188089003a155c1ba80091b4e0c1c069836d08ee0342019c063036202a400284b1214a289c3cf8faf0f3a1cb400888bf1176017c03089db0066309c55f403388f601d432d873518c200e41d6400380620174014806b011e149c026803500ce16ac00185850b0600740348098806301cc01480a90062318c0d8803309621e843d1875d0dbe1ec406c808700a6276c04189df0a4e1f142ce8385010a0d8c024801c80a700c401480a9036212c43d186df01b2021c06e80b10296014c015801d02ca11346794053806200a405481b109621e8c36f80d9010e00ac2458287001100c6019804500ce01cc014806b011e149c018801d0aae11dc8c4403180d602b4245803100f216aa019c0330006014c00e40798b0601a62d480968007011403581570052120c001810880a700a40198045220e1e8c3d8806b020e01cc2d480970b06217c194807700d6147c0228555044a03b40298c270135014e39a8507013e0eb2019c0290152318c08384b100a61e8c00e86df01ba02dc0198b0f0b5228d2019c107005202a425887a30dbe037405b818701b2011c3cf8faf00a60204004802908f602340ab833d09c601a429388bb144e0d44575874b00661e9c613830880d300a403c84af00d10206014847b0152041c25887a30dbe036404380dd016e014c00e8c630102028c57480090ebe0d8c02440a3820e12c43d186df01ba062405887a10f0e014c00e826d06c61d7c00285ab0d1210c4576409f8bae3d8a040c57d1816022c2ce809080930d3401583d907be059c22384128053012457880810052041c0068b270d52477451880b91616018c2938af123da01240068b27020e02041c1875b0ec21d743c186e30f8e03743b481890d1210c458c409d87f211747f087a30dbe011c3d8879d0f121dbc3578f9521a6050c17891e500c201c404e826b0876050436a40858b46155c022882b13d5014e0d8805280ff471c00b401f85ce007a009c08313d6277c00989e480d3000c03f401380260aea026c021018d008e16e800e803f110c039401b866e033200bc29f04e6003a00ac80d054a003a009c2af0f99003e00a80e900ae08fc00d801708b6005400789bd001a007a007c015001e00ac845847908c62a640098a92803f21c40cf8466802f003c11f801b19c2003400a80170096049200bc4b7002b008c4e6801b002e003c006801501ca405c181804b01cd0056011800d002e003c4e6801b010a338400a8a210606012c50b4015802e003c00a89cd003606cc7e887a90e8e19141638ce1004600343d186df0d5e00ac02581b5018e042c02e812910a602ec06c819d0f8a021c0a58363044605ec24890f9003d008e02689cd0036003c00b801500d2338404289a903663f443d487470c8a00344e3879d0f12008c61389c1137e028c1e883f913760d8c43b81b8802f003c22e847108e60134015809f138e270406d8641002d027e00688710112119a042c22500af2734039404d801e11d402689cd001e06b400a8fd102ae006c80b800d048a0432026c00f035a005423a8fd10f521d1c02b804d1f1a006a026c23f23d6013202bc9cd013e006c00781ad002a11d47e887a90e8e055c0528ce118be015c006882b010a00ba052c0a5001a0392052c01b001e06b400a84751fa21d243d4409f801e06b400a84751fa21ea43a383ab013e003411f801b014a006c00781ad002a11d47e887a90e8e1e743c4815719c2317c01183010426309c17a8a9f092a2a6c21c83f901461f6473940a598be039204fc00d009b003c510908b0099011e02f8046813b14cc31786331efd01ee1c383d8802b0054026c9cd00350056007804d202e0054006807a809b0c9c006807b061e0304025809e80830fe4215401588e602aa007c9cd0082003400d809d035e003c00a8a8515460de454a4015809a273400d809d035e003c358804106621d0c3d880150b4d0136007852714f1010600687fd0096192a00ac9cd009a1cb404e800f014a006c1668a511e9a074c0538a1f204a09443438583151e00540208213112901064e18a5b0fe2129a00ac09d001e02944e6801b059a))) (q (q (ReplayFast.packedGroup 4 0x66414800b801603244e680730032110c23f40039e9a000a00ec32b180a019200cc00b00a1004e30e8da88023186400a4009846632a2001c07f002900060068011005202a4000803500060fec256800900b223ac47389eb16462c5c58e87a30dbe011c3d8879d0f1209ac21c804102a618cc29c85230a3e149c04e82bc801300040018029015200d41fd84ad0022002403e90a5145e004c87c807d06c62bbc03187c48027000c000807d002200a40548035161202e45774009802200a40548001006a000c1fd84ad0f461ec436f879d0f121dbc00c8083104e27840128387003a004c4ef90d318c647945be8b9107220184004402583720fe44f1401d806a12b404190a507e226aa00cc62f002200a40548001006a000c1fd84ad0f461b7c3cf87af1f5e1e743c4876f20ce457c1c380a1214a0094637839f07fe233c516800f00322c1c00e8ac50a0e107c32d401da49a0072012c001006a00a4054800307f612b4008879d0f12457c05090a520ce1e8c36f822d004a018c5754025870e3e541f88b04803b084c4274019a1a6318c5be8b91072202340974011805202a4000803500060fec256879d0f12011401e806722be009c03b4009803245da000c003005202a40088001003a0f8400484a90f3a1e8c3c486df0f620094035805900fa) (ReplayFast.packedGroup 3 0x1e0158223021627340128005002a001c30c80c717ea02fc00c803b092a1932002c625000900260048056804f010c02b402580aa015a009c0130331008e05e8056801f17c400740218466015a00ec0131bb5006e1098056800b04cc0118271000a045c00d90de800b004c00e802304e20b1c0108005037a0b5c0258001005e214c6028741009e1c8c2ee8fdd05322b341298ab4803b008c08580df004609c4163800d00021fa4009801d0e821c8c01780bf10b231c42ee8f1513e1006e08282390476006a00ccde700270064009806f001d006616e87cf002700940078019004e0a4c1488012804f002c456402585ba)) (q (ReplayFast.packedGroup 1 0x2401280130216186402d8f3a8007001400a8619000e006c010800301260022003c005002a005c2e489cd001e009c0158223000e024c00f803f0045) (ReplayFast.packedGroup 0 0x273400580070006001400080c7001a0c44167801c800f000c002800b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23872 : (runProg 6 (evenMask 217) (s23872,get4 s23872 0) p23872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23872 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z990 20),Z5162,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2099,Z6310,Z2099,Z2099⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4410,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R Z5552 u106 106),Z1297,Z1297⟩,⟨Z2367,(R (R Z6646 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z7595,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4585 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z5722,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R Z6885 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R Z7778 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z728 15),Z4838,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5992,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5430,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2153,(R Z6452 u94 94),Z2153,Z2153⟩,⟨(R u124 Z3115 124),Z7305,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4470,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5581 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7654,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4630,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5744,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2657 20),(R Z6960 u94 94),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3560,(R (R Z7828 u40 40) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z752 79),(R Z4869 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1918,Z6064,Z1918,Z1918⟩,⟨(R Z2881 u24 24),(R (R (R Z7152 u40 40) u74 74) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4176 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5484 u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7349 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4516 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z5654,Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6770,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4680 u107 107) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5785 u100 100) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5110,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1950 u40 40),(R (R (R Z6142 u40 40) u74 74) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4346 u107 107),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1267,(R Z5532 u100 100),Z1267,Z1267⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨Z3201,Z7392,Z3201,Z3201⟩⟩,⟨⟨(R u88 Z385 88),Z4541,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6839,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩,⟨⟨Z690,Z4756,Z690,Z690⟩,⟨(R Z1763 u106 106),(R Z5844 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2779 u22 22),(R Z7058 u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3660⟩,⟨⟨Z961,(R Z5141 u106 106),Z961,Z961⟩,⟨Z1977,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1977,Z1977⟩,⟨(R Z2989 u60 60),(R Z7236 u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z5174 u106 106) u112 112),Z1038,Z1038⟩,⟨Z2109,Z6338,Z2109,Z2109⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7287 u82 82),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z249,Z4428,Z249,Z249⟩,⟨Z1301,Z5558,Z1301,Z1301⟩,⟨Z2382,(R (R Z6651 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u63 Z3241 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z478,Z4592,Z478,Z478⟩,⟨Z1510,Z5727,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6899 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7783,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z735 15),Z4850,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,(R (R Z6002 u40 40) u104 104),Z1873,Z1873⟩,⟨(R u63 Z2824 63),(R Z7129 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4146,Z35,Z35⟩,⟨Z1142,Z5455,Z1142,Z1142⟩,⟨Z2203,(R (R Z6466 u40 40) u104 104),Z2203,Z2203⟩,⟨Z3124,Z7324,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z290 86),Z4478,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1343,Z5599,Z1343,Z1343⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6747 u74 74),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7670 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4638,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1622,Z5751,Z1622,Z1622⟩,⟨(R Z2668 u60 60),(R Z6991 u94 94),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3575,(R (R Z7832 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z760 15),Z5088,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z6090,Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7157 u40 40) u74 74) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5510,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2330,(R (R Z6543 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4524,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,Z5660,Z1395,Z1395⟩,⟨(R u113 Z2530 113),Z6778,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R Z4696 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5797 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z7032,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5118,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1958,(R Z6158 u74 74),Z1958,Z1958⟩,⟨(R u113 Z2947 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4358,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1283,(R Z5538 u112 112),Z1283,Z1283⟩,⟨Z2355,(R (R Z6603 u40 40) u104 104),Z2355,Z2355⟩,⟨Z3211,(R (R Z7446 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z406,Z4550,Z406,Z406⟩,⟨Z1465,(R Z5709 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z6847,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R (R Z7750 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z695,(R Z4764 u112 112),Z695,Z695⟩,⟨Z1789,(R Z5851 u106 106),Z1789,Z1789⟩,⟨(R u86 Z2789 86),(R Z7066 u74 74),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3668⟩,⟨⟨(R Z966 u84 84),Z5145,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2019,(R Z6212 u82 82),Z2019,Z2019⟩,⟨(R u124 Z2995 124),(R (R Z7244 u82 82) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),Z5186,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),Z6414,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 (R u108 Z3107 108) 124),Z7294,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R Z268 u22 22),Z4440,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1305,(R (R Z5566 u106 106) u107 107),Z1305,Z1305⟩,⟨(R (R Z2395 u106 106) u112 112),Z6672,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4600 u107 107),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1519,(R Z5733 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R Z6915 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,(R (R Z7801 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z744 79),Z4854,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,Z6008,Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R Z7134 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4154,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5460 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),Z6490,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7332 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,Z4494,Z300,Z300⟩,⟨Z1364,(R Z5608 u100 100),Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6757 u40 40) u82 82) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3273 63),Z7677,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4656 u106 106),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R Z1630 u24 24),(R Z5758 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z6999,Z2700,Z2700⟩,⟨Z3593,Z7852,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z767 15),Z5102,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R Z6108 u74 74),Z1931,Z1931⟩,⟨(R u88 Z2898 88),(R Z7167 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z5517 u112 112),Z1235,Z1235⟩,⟨Z2342,Z6554,Z2342,Z2342⟩,⟨Z3177,(R (R Z7363 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z354,(R Z4530 u107 107),Z354,Z354⟩,⟨(R u76 Z1423 76),(R Z5671 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2534 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3341,(R Z7722 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z658 79),Z4708,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,(R (R Z5803 u107 107) u112 112),Z1735,Z1735⟩,⟨Z2753,(R (R Z7040 u74 74) u82 82),Z2753,Z2753⟩,Z3639⟩,⟨⟨(R Z889 u22 22),Z5129,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1969,(R Z6172 u82 82),Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4374,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R Z5543 u100 100),Z1288,Z1288⟩,⟨Z2359,(R (R Z6630 u40 40) u104 104),Z2359,Z2359⟩,⟨Z3220,(R (R Z7471 u40 40) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z420 1),(R Z4556 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1491,(R (R Z5713 u100 100) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7755,Z3456,Z3456⟩⟩,⟨⟨Z712,(R Z4806 u106 106),Z712,Z712⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5964 u82 82),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u86 Z2794 86),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3682⟩,⟨⟨(R u20 Z973 20),(R (R Z5153 u100 100) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2027 u104 104),Z6244,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3006 124),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,(R Z3959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4036 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z5420,Z1075,Z1075⟩,⟨Z2143,(R (R Z6424 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u124 (R u108 Z3111 108) 124),(R (R Z7300 u40 40) u104 104),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4456 u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1310,(R Z5571 u106 106),Z1310,Z1310⟩,⟨(R Z2399 u106 106),(R (R Z6731 u74 74) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),Z7646,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4610,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5739 u107 107) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6924,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R (R Z7819 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z748 79),(R Z4859 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6042,Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z7139 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4164 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),(R (R Z5466 u100 100) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2317,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2317,Z2317⟩,⟨(R u63 Z3139 63),Z7339,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4510,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z5618 u106 106),Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z6766,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4660 u106 106) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1655 u94 94),(R (R Z5773 u100 100) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2717 49),Z7012,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3602⟩,⟨⟨(R u79 Z787 79),Z5106,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1941,(R Z6130 u74 74),Z1941,Z1941⟩,⟨Z2912,(R Z7175 u82 82),Z2912,Z2912⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1256,(R Z5525 u106 106),Z1256,Z1256⟩,⟨Z2347,Z6566,Z2347,Z2347⟩,⟨Z3197,(R (R Z7380 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4535,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u76 Z1432 76),Z5679,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2538 113),Z6826,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R Z7734 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4720 u112 112),Z676,Z676⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5819 u106 106) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2775 u22 22),(R (R Z7047 u74 74) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3649⟩,⟨⟨(R u20 Z924 20),Z5137,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1973 u104 104),(R Z6194 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2982,(R Z7226 u82 82),Z2982,Z2982⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4386,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,(R (R Z5547 u100 100) u112 112),Z1293,Z1293⟩,⟨Z2363,(R (R Z6640 u40 40) u104 104),Z2363,Z2363⟩,⟨(R Z3227 u94 94),Z7577,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),(R Z5718 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6873,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3467,Z7764,Z3467,Z3467⟩⟩,⟨⟨(R Z721 u94 94),Z4817,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R u86 Z2799 86),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3688⟩,⟨⟨(R u20 Z980 20),(R Z5158 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2084,(R (R Z6266 u40 40) u104 104),Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z7264 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z5164,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2104,Z6312,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4418,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,Z5554,Z1298,Z1298⟩,⟨Z2368,(R (R Z6647 u40 40) u104 104),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z465,(R Z4586 u100 100),Z465,Z465⟩,⟨Z1504,Z5724,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6891 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R (R Z7779 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),Z4840,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5994,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R (R Z7124 u74 74) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5436 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2154,Z6454,Z2154,Z2154⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7306,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4472,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5583 u112 112),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6742 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4632,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5746,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2660 20),Z6961,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3566,(R (R Z7829 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4885 u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,(R (R Z6075 u40 40) u104 104),Z1919,Z1919⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7154 u40 40) u74 74) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4178,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5490 u106 106) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2327,Z6538,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z7350 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4518,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R Z5656 u106 106),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7708 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),(R Z4684 u107 107),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5111 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1955,(R (R (R Z6143 u40 40) u74 74) u104 104),Z1955,Z1955⟩,⟨(R u113 Z2940 113),(R Z7184 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4350,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1268,Z5533,Z1268,Z1268⟩,⟨Z2352,Z6590,Z2352,Z2352⟩,⟨Z3203,Z7393,Z3203,Z3203⟩⟩,⟨⟨(R u88 Z391 88),Z4542,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1452,(R Z5704 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7746,Z3399,Z3399⟩⟩,⟨⟨Z691,Z4757,Z691,Z691⟩,⟨Z1765,(R Z5846 u106 106),Z1765,Z1765⟩,⟨Z2781,(R (R (R Z7061 u40 40) u74 74) u104 104),Z2781,Z2781⟩,Z3661⟩,⟨⟨Z962,(R Z5142 u107 107),Z962,Z962⟩,⟨(R Z2001 u40 40),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2990,(R Z7237 u82 82),Z2990,Z2990⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1044 u22 22),(R Z5175 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2130 u106 106) u107 107),Z6346,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u124 Z3101 124),(R Z7290 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z256,(R Z4432 u100 100),Z256,Z256⟩,⟨Z1302,(R Z5559 u106 106),Z1302,Z1302⟩,⟨Z2383,(R (R Z6652 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R (R Z7615 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4594 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1512,(R Z5728 u112 112),Z1512,Z1512⟩,⟨(R u113 Z2622 113),(R Z6901 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,Z7793,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z4851,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1874,(R (R Z6003 u40 40) u104 104),Z1874,Z1874⟩,⟨(R u63 Z2826 63),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1150 u24 24),(R Z5457 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2210 u44 44),(R (R Z6468 u40 40) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z291,Z4482,Z291,Z291⟩,⟨Z1344,(R Z5601 u106 106),Z1344,Z1344⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6748 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z7671 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4640,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1627 u24 24),(R (R Z5754 u100 100) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u124 Z2678 124),Z6993,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3578,Z7837,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z761 15),Z5091,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨Z2886,(R Z7159 u74 74),Z2886,Z2886⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5511 u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2331,(R (R Z6544 u40 40) u104 104),Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z7356,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4526 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u20 Z1396 20),Z5662,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2531 113),(R Z6782 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z4698,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z7035,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1959,(R Z6162 u74 74),Z1959,Z1959⟩,⟨(R u113 Z2952 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩,⟨⟨⟨Z194,Z4360,Z194,Z194⟩,⟨Z1285,Z5539,Z1285,Z1285⟩,⟨Z2356,(R (R Z6604 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3214,(R (R Z7454 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z408 1),Z4551,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1468,(R (R Z5710 u100 100) u106 106),Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7751 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z696,Z4765,Z696,Z696⟩,⟨Z1791,(R Z5865 u112 112),Z1791,Z1791⟩,⟨Z2790,(R Z7067 u74 74),Z2790,Z2790⟩,Z3670⟩,⟨⟨(R Z967 u84 84),Z5147,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,(R Z6222 u82 82),Z2022,Z2022⟩,⟨Z2998,(R (R Z7245 u82 82) u94 94),Z2998,Z2998⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1051 86),(R Z5189 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2135 u107 107),Z6416,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u124 Z3108 124),(R Z7296 u94 94),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4448 u107 107),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1306,(R Z5567 u106 106),Z1306,Z1306⟩,⟨(R (R Z2396 u106 106) u112 112),Z6706,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7640 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z484,Z4604,Z484,Z484⟩,⟨(R Z1522 u22 22),(R (R Z5734 u106 106) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2633 113),Z6917,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R (R Z7802 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z745 79),(R Z4855 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,Z6018,Z1892,Z1892⟩,⟨(R u127 Z2841 127),(R Z7135 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4156,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),Z5461,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,(R Z6494 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3136 63),Z7333,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4498 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1366,(R (R Z5610 u100 100) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z6760 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),Z7682,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4657 u106 106) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1631 u24 24),(R Z5760 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2705 49),Z7000,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3595⟩,⟨⟨(R u15 Z768 15),Z5103,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,(R Z6110 u74 74),Z1932,Z1932⟩,⟨(R u88 Z2900 88),(R Z7169 u74 74),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z5521,Z1236,Z1236⟩,⟨Z2343,Z6558,Z2343,Z2343⟩,⟨Z3194,Z7367,Z3194,Z3194⟩⟩,⟨⟨Z364,(R Z4532 u107 107),Z364,Z364⟩,⟨(R u124 Z1424 124),(R Z5673 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2535 113),Z6812,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z7727 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),(R Z4710 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1736,(R Z5807 u112 112),Z1736,Z1736⟩,⟨Z2755,(R (R Z7043 u74 74) u82 82),Z2755,Z2755⟩,Z3641⟩,⟨⟨Z917,(R Z5131 u106 106),Z917,Z917⟩,⟨Z1970,(R Z6182 u82 82),Z1970,Z1970⟩,⟨(R u113 Z2958 113),(R Z7219 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4378,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R (R Z5544 u100 100) u106 106),Z1289,Z1289⟩,⟨Z2360,(R (R Z6631 u40 40) u104 104),Z2360,Z2360⟩,⟨Z3224,Z7475,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z421 1),(R Z4560 u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1492,(R Z5714 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2568 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7756,Z3458,Z3458⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4814,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1814 u100 100),Z5968,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2795 86),(R Z7101 u74 74),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3683⟩,⟨⟨(R u20 Z974 20),(R Z5154 u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2028 u104 104),Z6248,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3009,(R Z7251 u82 82),Z3009,Z3009⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5422,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2144,Z6428,Z2144,Z2144⟩,⟨(R u124 Z3112 124),Z7301,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u86 Z276 86),Z4458,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1314,(R Z5576 u107 107),Z1314,Z1314⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6736 u74 74),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7649,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4618,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5740 u107 107),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R (R Z6925 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3553,(R (R Z7820 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4861 u100 100) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z6050,Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z7141 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R Z5470 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2318,(R Z6522 u94 94),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7343 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4513 u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1376,(R (R Z5634 u106 106) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2522 49),Z6767,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7693 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4664 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1659,(R (R Z5778 u100 100) u107 107),Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z7014,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5107,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1942,(R Z6134 u74 74),Z1942,Z1942⟩,⟨(R u49 Z2914 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4340,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R Z5528 u112 112),Z1259,Z1259⟩,⟨Z2348,Z6568,Z2348,Z2348⟩,⟨Z3198,(R (R Z7381 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4536,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u124 Z1433 124),(R (R Z5689 u106 106) u112 112),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2540 113),Z6828,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7735,Z3392,Z3392⟩⟩,⟨⟨Z683,Z4726,Z683,Z683⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5838 u106 106) u107 107),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2776 u22 22),(R (R Z7050 u74 74) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3652⟩,⟨⟨Z934,(R Z5138 u100 100),Z934,Z934⟩,⟨(R Z1974 u104 104),(R Z6196 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2983,(R (R Z7227 u82 82) u94 94),Z2983,Z2983⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4390,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,(R Z5548 u100 100),Z1294,Z1294⟩,⟨Z2364,(R (R Z6642 u40 40) u104 104),Z2364,Z2364⟩,⟨(R Z3228 u94 94),(R (R (R Z7581 u40 40) u94 94) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4574 u100 100) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),(R Z5719 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2573 113),Z6878,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7765,Z3488,Z3488⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4819 u106 106),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1822,(R Z5986 u94 94),Z1822,Z1822⟩,⟨Z2800,(R Z7112 u74 74),Z2800,Z2800⟩,Z3697⟩,⟨⟨(R u20 Z984 20),(R Z5159 u107 107),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2087,(R (R Z6268 u40 40) u104 104),Z2087,Z2087⟩,⟨(R u63 Z3037 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5172 u106 106) u107 107),Z1023,Z1023⟩,⟨Z2105,(R (R Z6322 u40 40) u104 104),Z2105,Z2105⟩,⟨(R u127 Z3062 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R Z5555 u112 112),Z1299,Z1299⟩,⟨Z2369,(R (R Z6648 u40 40) u104 104),Z2369,Z2369⟩,⟨(R u63 Z3237 63),Z7609,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z466,(R Z4587 u100 100),Z466,Z466⟩,⟨Z1506,(R Z5725 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2608 49),(R Z6893 u74 74),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R (R Z7780 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5996,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R (R Z7127 u74 74) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z5447 u106 106),Z1129,Z1129⟩,⟨Z2155,Z6456,Z2155,Z2155⟩,⟨(R u124 (R u108 Z3117 108) 124),(R Z7321 u94 94),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨Z288,(R Z4474 u100 100),Z288,Z288⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5585,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6744 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4634 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5747 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2663 20),(R (R Z6975 u40 40) u104 104),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3572,(R (R Z7830 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z4886 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,(R (R Z6076 u40 40) u104 104),Z1920,Z1920⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7155 u40 40) u74 74) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4180,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 Z1218 88),(R Z5493 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2328,Z6540,Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7351 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4520,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R Z5657 u107 107),Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6775,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7710 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R Z4690 u107 107),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5789 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5112,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1956,(R (R (R Z6144 u40 40) u74 74) u104 104),Z1956,Z1956⟩,⟨(R u113 Z2943 113),(R Z7186 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4354 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1280,Z5534,Z1280,Z1280⟩,⟨Z2353,Z6598,Z2353,Z2353⟩,⟨Z3208,(R (R Z7427 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u88 Z393 88),Z4544,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1455,Z5706,Z1455,Z1455⟩,⟨(R u49 Z2545 49),Z6842,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z7747,Z3412,Z3412⟩⟩,⟨⟨Z692,Z4759,Z692,Z692⟩,⟨Z1770,(R (R Z5847 u106 106) u112 112),Z1770,Z1770⟩,⟨(R u86 Z2783 86),(R Z7062 u74 74),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3665⟩,⟨⟨(R Z964 u84 84),Z5143,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2002 u40 40),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u60 60),(R (R Z7238 u82 82) u94 94),(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4014,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1045 u22 22),(R Z5177 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6410,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u124 (R u108 Z3105 108) 124),(R Z7291 u82 82),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z258,Z4434,Z258,Z258⟩,⟨Z1303,Z5561,Z1303,Z1303⟩,⟨Z2384,Z6662,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4596 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1513,Z5729,Z1513,Z1513⟩,⟨(R u113 Z2623 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,(R (R Z7799 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z742 79),(R Z4852 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1879,(R (R Z6004 u40 40) u104 104),Z1879,Z1879⟩,⟨(R u127 Z2834 127),(R Z7131 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1151 u24 24),(R Z5458 u107 107),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2211 u44 44),Z6472,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3126 63),Z7328,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4488 u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1345,(R Z5604 u112 112),Z1345,Z1345⟩,⟨(R Z2477 u44 44),(R Z6752 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4646,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1628 u24 24),(R Z5756 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u124 Z2684 124),(R (R Z6994 u40 40) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3589,Z7839,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z762 15),Z5093,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,Z6098,Z1929,Z1929⟩,⟨(R u88 Z2889 88),(R Z7160 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),Z5512,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2339,Z6546,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7359,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z349,(R Z4528 u106 106),Z349,Z349⟩,⟨(R u20 Z1399 20),(R (R Z5668 u100 100) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2532 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),Z4700,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5799 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z7036,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5127,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1967,(R Z6166 u74 74),Z1967,Z1967⟩,⟨(R u113 Z2953 113),(R Z7199 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4366,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,Z5541,Z1286,Z1286⟩,⟨Z2357,Z6618,Z2357,Z2357⟩,⟨Z3215,(R (R Z7468 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R (R Z5711 u100 100) u107 107),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R (R Z7752 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z697,Z4767,Z697,Z697⟩,⟨Z1810,(R Z5958 u74 74),Z1810,Z1810⟩,⟨(R u86 Z2792 86),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3672⟩,⟨⟨Z969,(R Z5148 u100 100),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z6230 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3002 124),(R (R Z7246 u82 82) u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),Z5191,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2141,(R (R Z6422 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u124 (R u108 Z3109 108) 124),Z7297,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R Z271 u22 22),Z4450,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1307,(R (R Z5568 u106 106) u112 112),Z1307,Z1307⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6713 u74 74),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z7642 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4606 u112 112),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1525 u22 22),(R Z5735 u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2634 113),Z6919,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z7813,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z746 79),Z4856,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z7136 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4158,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z5463,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z7334,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4502,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R (R Z5613 u100 100) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z6761 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7686,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4658 u106 106) u112 112),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u88 Z1649 88),(R Z5767 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2706 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3596⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5104,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1933,(R Z6118 u74 74),Z1933,Z1933⟩,⟨(R u88 Z2903 88),(R Z7171 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R Z5522 u100 100),Z1247,Z1247⟩,⟨Z2344,Z6562,Z2344,Z2344⟩,⟨Z3195,Z7375,Z3195,Z3195⟩⟩,⟨⟨(R Z374 u24 24),Z4533,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1426 76),(R Z5676 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2536 113),Z6814,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R Z7729 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R Z4712 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,Z5810,Z1737,Z1737⟩,⟨Z2764,(R (R Z7044 u74 74) u82 82),Z2764,Z2764⟩,Z3642⟩,⟨⟨(R u20 Z922 20),(R Z5134 u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1971 u104 104),(R Z6186 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2965,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2965,Z2965⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4380,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R (R Z5545 u100 100) u107 107),Z1290,Z1290⟩,⟨Z2361,(R (R Z6632 u40 40) u104 104),Z2361,Z2361⟩,⟨(R Z3225 u94 94),(R Z7567 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4564 u100 100) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1494 u94 94),(R Z5716 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,Z7758,Z3460,Z3460⟩⟩,⟨⟨(R Z719 u74 74),Z4815,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5970,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u86 Z2797 86),(R Z7106 u74 74),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3684⟩,⟨⟨(R u20 Z978 20),(R Z5156 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,Z6256,Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R Z7256 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5424 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2145,Z6438,Z2145,Z2145⟩,⟨(R u124 (R u108 Z3113 108) 124),Z7303,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u86 Z281 86),Z4460,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1318,(R Z5577 u112 112),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6737 u74 74) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7651,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5742 u107 107),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6935 u94 94),Z2647,Z2647⟩,⟨Z3557,(R (R Z7822 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z750 79),(R Z4865 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,Z6054,Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R Z5472 u100 100),Z1181,Z1181⟩,⟨Z2319,(R Z6530 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z7345 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4514 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R Z5635 u106 106),Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z6768 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7696 u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4670 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5782 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z7015,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5108 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1943,(R Z6136 u74 74),Z1943,Z1943⟩,⟨(R u49 Z2920 49),(R Z7178 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3814⟩⟩,⟨⟨⟨Z141,(R Z4342 u106 106),Z141,Z141⟩,⟨Z1260,Z5529,Z1260,Z1260⟩,⟨Z2349,(R (R Z6575 u40 40) u104 104),Z2349,Z2349⟩,⟨Z3199,(R (R Z7382 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4538 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u124 (R u76 Z1436 76) 124),(R Z5690 u106 106),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2541,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2541,Z2541⟩,⟨Z3393,Z7737,Z3393,Z3393⟩⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨(R Z1761 u100 100),(R (R (R Z5839 u106 106) u107 107) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2777 u22 22),(R (R Z7052 u74 74) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3654⟩,⟨⟨Z935,Z5139,Z935,Z935⟩,⟨Z1975,(R Z6198 u82 82),Z1975,Z1975⟩,⟨Z2984,(R (R (R Z7231 u40 40) u82 82) u104 104),Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4406 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,(R Z5550 u100 100),Z1295,Z1295⟩,⟨Z2365,(R (R Z6643 u40 40) u104 104),Z2365,Z2365⟩,⟨(R Z3229 u94 94),(R Z7587 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4576 u100 100) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,Z5720,Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6880,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7767,Z3489,Z3489⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4822 u112 112),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1828,(R Z5988 u94 94),Z1828,Z1828⟩,⟨Z2806,(R Z7115 u74 74),Z2806,Z2806⟩,Z3701⟩,⟨⟨(R u20 Z985 20),Z5160,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2089,Z6292,Z2089,Z2089⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4007,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,(R Z5173 u106 106),Z1037,Z1037⟩,⟨Z2108,(R (R Z6323 u40 40) u104 104),Z2108,Z2108⟩,⟨(R u124 Z3099 124),(R Z7282 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z247,Z4426,Z247,Z247⟩,⟨Z1300,Z5556,Z1300,Z1300⟩,⟨Z2370,(R (R Z6650 u40 40) u104 104),Z2370,Z2370⟩,⟨(R u63 Z3238 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z476,(R Z4588 u100 100),Z476,Z476⟩,⟨Z1507,(R Z5726 u107 107),Z1507,Z1507⟩,⟨Z2619,(R (R (R Z6894 u40 40) u74 74) u104 104),Z2619,Z2619⟩,⟨Z3510,(R (R Z7781 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),(R Z4849 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z7128 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4145,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R Z5454 u100 100),Z1141,Z1141⟩,⟨Z2156,Z6460,Z2156,Z2156⟩,⟨(R u124 Z3119 124),Z7322,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4476 u100 100),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1341,Z5589,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6746 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4636 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1606,(R Z5749 u112 112),Z1606,Z1606⟩,⟨(R u20 Z2666 20),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3574,(R (R Z7831 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z757 79),(R Z4888 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1922,Z6078,Z1922,Z1922⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7156 u40 40) u74 74) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4186,Z88,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5509,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2329,(R (R Z6542 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7353,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4522,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5659 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2529 113),Z6776,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,(R Z7711 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),(R Z4694 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5796 u106 106) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5114,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1957,(R Z6148 u74 74),Z1957,Z1957⟩,⟨(R u113 Z2946 113),(R Z7190 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4356 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1282,(R Z5535 u106 106),Z1282,Z1282⟩,⟨Z2354,Z6600,Z2354,Z2354⟩,⟨Z3209,(R Z7441 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z401 u104 104),Z4549,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1456,(R Z5708 u100 100),Z1456,Z1456⟩,⟨(R u49 Z2546 49),Z6844,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7748 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z694,(R Z4761 u106 106),Z694,Z694⟩,⟨Z1788,(R (R Z5849 u106 106) u112 112),Z1788,Z1788⟩,⟨(R u86 Z2788 86),(R Z7064 u74 74),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3666⟩,⟨⟨(R Z965 u84 84),(R Z5144 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2016,Z2016⟩,⟨(R u124 Z2992 124),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R Z5183 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6412,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u124 Z3106 124),(R Z7292 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z262,Z4438,Z262,Z262⟩,⟨Z1304,(R Z5562 u112 112),Z1304,Z1304⟩,⟨Z2394,Z6670,Z2394,Z2394⟩,⟨(R u127 Z3249 127),Z7622,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4598 u107 107),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1516,Z5731,Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7800 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z743 79),(R Z4853 u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,Z6006,Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R Z7133 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4152 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z5459,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),Z6482,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z7330,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z295,(R Z4490 u107 107),Z295,Z295⟩,⟨Z1363,Z5607,Z1363,Z1363⟩,⟨(R Z2478 u40 40),(R (R Z6753 u82 82) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),Z7675,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4654 u106 106),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1629,(R (R Z5757 u100 100) u112 112),Z1629,Z1629⟩,⟨(R (R Z2696 u84 84) u100 100),Z6997,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3591,Z7841,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),(R Z5095 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R (R Z6102 u74 74) u82 82),Z1930,Z1930⟩,⟨(R u88 Z2892 88),(R Z7162 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4320,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5514 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2341,Z6548,Z2341,Z2341⟩,⟨Z3175,Z7361,Z3175,Z3175⟩⟩,⟨⟨Z353,(R Z4529 u107 107),Z353,Z353⟩,⟨(R u20 Z1405 20),(R Z5669 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2533 113),Z6810,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3335,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z657 79),Z4706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1723,(R Z5801 u106 106),Z1723,Z1723⟩,⟨Z2750,(R (R Z7037 u74 74) u82 82),Z2750,Z2750⟩,Z3637⟩,⟨⟨(R u20 Z878 20),(R Z5128 u100 100),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1968,(R Z6168 u74 74),Z1968,Z1968⟩,⟨(R u113 Z2955 113),(R Z7215 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4370,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5542 u100 100),Z1287,Z1287⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,⟨Z3217,(R (R Z7470 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z415 1),(R Z4554 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R Z5712 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R Z7753 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z706,Z4802,Z706,Z706⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5962 u82 82),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2793,(R (R Z7096 u74 74) u94 94),Z2793,Z2793⟩,Z3680⟩,⟨⟨(R u20 Z972 20),(R (R Z5150 u100 100) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2025 u104 104),(R Z6232 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3004 124),(R (R Z7247 u82 82) u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),Z5419,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2142,(R (R Z6423 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u124 Z3110 124),Z7299,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4454 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1308,(R Z5569 u106 106),Z1308,Z1308⟩,⟨(R Z2398 u112 112),(R (R Z6724 u40 40) u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3253 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,(R Z4608 u112 112),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6921 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7817,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),Z4858,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R Z6030 u74 74),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R Z5464 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2316,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2316,Z2316⟩,⟨(R u63 Z3138 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4504,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z5616 u100 100),Z1370,Z1370⟩,⟨(R u49 Z2511 49),(R Z6763 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7689 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R (R Z4659 u106 106) u112 112),Z618,Z618⟩,⟨(R u88 Z1650 88),(R (R (R Z5770 u100 100) u106 106) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2707 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3601⟩,⟨⟨(R u79 Z786 79),(R Z5105 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,(R (R Z6126 u74 74) u94 94),Z1934,Z1934⟩,⟨(R Z2906 u104 104),(R Z7173 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4332 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z5523,Z1248,Z1248⟩,⟨Z2345,Z6564,Z2345,Z2345⟩,⟨Z3196,(R (R Z7379 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z375 u40 40),Z4534,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5677,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u113 Z2537 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z7731 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z4718 u112 112),Z671,Z671⟩,⟨Z1757,(R Z5813 u112 112),Z1757,Z1757⟩,⟨Z2767,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z2767,Z2767⟩,Z3644⟩,⟨⟨(R u20 Z923 20),Z5135,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1972 u104 104),(R (R Z6190 u82 82) u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2971,(R Z7223 u82 82),Z2971,Z2971⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4384 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R Z5546 u100 100),Z1292,Z1292⟩,⟨Z2362,(R (R Z6639 u40 40) u104 104),Z2362,Z2362⟩,⟨(R Z3226 u94 94),(R (R Z7571 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4568 u100 100) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1495 u94 94),Z5717,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6870,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,Z7763,Z3465,Z3465⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4816 u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1817 u107 107),Z5978,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u86 Z2798 86),(R Z7108 u74 74),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3686⟩,⟨⟨(R u20 Z979 20),Z5157,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z3018,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3018,Z3018⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1112 86),(R Z5427 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2146,Z6448,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3114 108) 124),Z7304,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨Z282,Z4466,Z282,Z282⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z5580,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6738 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4628 u107 107),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5743 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2654 20),(R (R Z6939 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3559,(R (R Z7827 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z751 79),(R Z4867 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,Z6062,Z1911,Z1911⟩,⟨Z2859,(R Z7150 u74 74),Z2859,Z2859⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4174 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5474 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2321,Z6534,Z2321,Z2321⟩,⟨(R u127 Z3152 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4515 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,(R Z5653 u100 100),Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6769,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),(R Z4676 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5783 u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3615⟩,⟨⟨Z811,(R Z5109 u107 107),Z811,Z811⟩,⟨Z1944,(R Z6138 u74 74),Z1944,Z1944⟩,⟨(R u49 Z2921 49),(R Z7180 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4344 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1262,Z5531,Z1262,Z1262⟩,⟨Z2350,(R (R Z6576 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3200,Z7387,Z3200,Z3200⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4540 u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5692 u106 106),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u49 Z2542 49),(R Z6836 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7741 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z689,Z4754,Z689,Z689⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5843 u106 106) u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2778 u22 22),(R (R Z7057 u74 74) u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3656⟩,⟨⟨Z960,Z5140,Z960,Z960⟩,⟨(R Z1976 u104 104),(R Z6200 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2987 u60 60),(R Z7234 u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4408 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1296,Z5551,Z1296,Z1296⟩,⟨Z2366,(R (R Z6644 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u63 Z3232 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4580 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R Z5721 u112 112),Z1501,Z1501⟩,⟨Z2594,(R (R Z6884 u74 74) u82 82),Z2594,Z2594⟩,⟨Z3491,Z7768,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z726 15),Z4825,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨(R u63 Z2808 63),(R Z7117 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R u20 Z986 20),(R Z5161 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2090,Z6302,Z2090,Z2090⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23872 ok23872)
