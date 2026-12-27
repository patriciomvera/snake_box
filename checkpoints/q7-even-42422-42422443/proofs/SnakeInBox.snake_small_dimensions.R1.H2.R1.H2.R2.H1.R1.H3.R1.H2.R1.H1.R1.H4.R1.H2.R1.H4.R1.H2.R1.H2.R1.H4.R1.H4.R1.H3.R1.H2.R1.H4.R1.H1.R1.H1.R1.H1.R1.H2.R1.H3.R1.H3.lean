import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 828753594659684388) (lf 57349)) (node (lf 1564815) (lf 1080987066810892384) (lf 108858899562566) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 1080987063388209196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 1004411581171810364) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122371432583) (lf 3195253) (lf 1098989367538040868) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 927825091356885016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315480589) (lf 131954818023488) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 115461539430482) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512712200) (lf 927831143905607708) (lf 828755795830571050) (lf 10035389081661512712200)) (node (lf 102816619585683) (lf 109961632284700) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 1099000913752653832) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 8560054936911655288840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416393367) (lf 1008905283517022260) (lf 891813886658396216) (lf 12416393367)) (node (lf 1531963) (lf 119860189937704) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 1004400584578973734) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260681) (lf 8560036924712169029644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3408207) (lf 909820588183601188) (lf 1204359)) (node (lf 15100813469) (lf 927820693310341136) (lf 134148203937872) (lf 15100813469)) (node (lf 1630279) (lf 963869282075672628) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 122608700489796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885804043) (lf 3539327) (lf 134148204101668) (lf 2885804043)) (node (lf 1053937981793255562) (lf 900819991233216536) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 1008923977697722454) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072821) (lf 1044957723861254236) (lf 2072821) (lf 2072821))) (node (node (lf 12013723795) (lf 13423370280) (lf 8560199070791429079082) (lf 12013723795)) (node (lf 64325255864357) (lf 8855419025868775440412) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 105012756348940) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 846751502642413576) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 107214866481210) (lf 101162318233656) (lf 14698111123)) (node (lf 138001260044443) (lf 810743593928343596) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 105014501408806) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7453313345080875483148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 891813885987192868) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 927851484065415184) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823))) (node (node (lf 3020038157) (lf 89620398538776) (lf 8117396146029278461990) (lf 3020038157)) (node (lf 11068532865973856010252) (lf 8855446045267516456984) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583965201) (lf 8265123247394833252438) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 630578720528236552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286277) (lf 10939269164) (lf 846774591849726002) (lf 1286277)) (node (lf 65424767508531) (lf 138546786959400) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057693) (lf 122604942622732) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 74772696924168) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 119857706909760) (lf 103361341423676) (lf 103914386186381)) (node (lf 68723570860061) (lf 100059853537324) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 105014769844266) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 882782498147827724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 103361341259812) (lf 11208351879)) (node (lf 819750800901554310) (lf 9297861658262689251352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509461643) (lf 1008908577555349562) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 1044946171204460618) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 1008895936929988632) (lf 909818389563260966) (lf 9731956871)) (node (lf 16107552912) (lf 927827290380140572) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 860288693024784392) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 74774038741000) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 109964250431534) (lf 1098976173398622258) (lf 14429642887)) (node (lf 31339772813353) (lf 1008906378532012072) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 122609103093796) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 846753699786424332) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 138551888470140) (lf 8560199085085080240196) (lf 221199)) (node (lf 139100905971869) (lf 138546787123244) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257863) (lf 97863783407666) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 909804097791148044) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 909818389160312868) (lf 90119)) (node (lf 2214830105) (lf 1135039060579942512) (lf 1044946171204337738) (lf 2214830105)) (node (lf 581699) (lf 963880283097710638) (lf 581699) (lf 581699)) (node (lf 16175145161) (lf 105015977639996) (lf 16175145161) (lf 16175145161))) (node (node (lf 110510650499205) (lf 3252619) (lf 127550328799268) (lf 110510650499205)) (node (lf 58827026571307) (lf 1080947480969183256) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315628113) (lf 1008919572671742016) (lf 7315628113) (lf 7315628113)) (node (lf 1675407238955417700) (lf 115455969452114) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88520417976457) (lf 1008895937198424092) (lf 7305757423382114566186) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 1134992876326354972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348761) (lf 1004393985764278284) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658288700) (lf 801715507710803976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393353) (lf 837769597188259894) (lf 909828285704781880) (lf 12416393353)) (node (lf 67623924949035) (lf 1008919572671741992) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 7231889365801174908940) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195219) (lf 1044928579017981988) (lf 1335435)) (node (lf 1008894837687255184) (lf 1134986279256391696) (lf 127550597431376) (lf 1008894837687255184)) (node (lf 12027736546106338197510) (lf 1135006070465888308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389500973) (lf 107758515585092) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 783715955024183312) (lf 7305676356389798494246) (lf 10403029131)) (node (lf 24741897609229) (lf 1008889885857677336) (lf 24741897609229) (lf 24741897609229)) (node (lf 999912930287337614) (lf 1080983770759037018) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007221) (lf 127550597431391) (lf 2007221) (lf 2007221))) (node (node (lf 14161436819) (lf 123151745089571) (lf 1044928579018293290) (lf 14161436819)) (node (lf 103916265447603) (lf 9298239962830412316700) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675162) (lf 945832893937762316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 9002857859474782650376) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 1098979471933669432) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 109962840096812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 860290894329774122) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8117396131735627300876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 101160975794212) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 1080973871396290576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147913) (lf 9298239976024551850036) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 122608834773062) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 783715955561054232) (lf 846767994779959334) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 85766202261532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 9298167937122211463254) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896633) (lf 747672307484622856) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 113260637044780) (lf 9002893911361545863218) (lf 1237015)) (node (lf 101717107957911) (lf 837768490630152232) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 122606955348004) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 1098953083654373384) (lf 2023615) (lf 2023615))) (node (node (lf 12684894365) (lf 131952334995520) (lf 1098981670956761148) (lf 12684894365)) (node (lf 35738221912093) (lf 1080963973643681836) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 860290894866645042) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 8560172032700990390284) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 107757508788260) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 83567179005976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1135017069743407162) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 122609103372362) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 107212853018652) (lf 990883183661285414) (lf 13892706443)) (node (lf 1466419) (lf 1080949679992438812) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 882780300131205128) (lf 1810629) (lf 1810629)) (node (lf 16980599027) (lf 6936723444023752441864) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759301641) (lf 1008901984982138926) (lf 7453331383668640809016) (lf 31337759301641)) (node (lf 31339772715033) (lf 1008908577555300392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 115461539381284) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 76971182948364) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 990899676335702084) (lf 1319067)) (node (lf 138551150198940) (lf 123158724870188) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 882810542673657912) (lf 16577781959) (lf 16577781959)) (node (lf 3309881) (lf 1044912086343876620) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 1044926379994693668) (lf 286739)) (node (lf 2214797329) (lf 8264825971336519286800) (lf 8560280153176907939914) (lf 2214797329)) (node (lf 1630403) (lf 819754092523339828) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1098983325056270396) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 115455969345572) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 810731500105793560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241689613) (lf 1008926169741606976) (lf 6241689613) (lf 6241689613)) (node (lf 13724936101522781798452) (lf 120952655151192) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 720655664502898824) (lf 10939105320) (lf 846770195682263082) (lf 720655664502898824)) (node (lf 33538930286643) (lf 1080973872201596956) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 860288693293219852) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 828737103596027912) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 963870386754863158) (lf 990893079265935416) (lf 6107144219)) (node (lf 103916399648923) (lf 1080981565829988392) (lf 103916399648923) (lf 103916399648923)) (node (lf 942115) (lf 105014501179430) (lf 942115) (lf 942115)) (node (lf 3490065) (lf 765688908372852748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 846774590507466788) (lf 7158066364012550996100)) (node (lf 417827) (lf 927820693310373904) (lf 1044956067077619804) (lf 417827)) (node (lf 113812943986823) (lf 1080973873812209716) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 1044942872669577284) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 109964250185744) (lf 765703203366191142) (lf 13624270987)) (node (lf 59926403964941) (lf 963880281621315608) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223439) (lf 1135039060915486832) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 630578717038575624) (lf 2023543) (lf 2023543))) (node (node (lf 1286291) (lf 131952334995496) (lf 990885383758381098) (lf 1286291)) (node (lf 16443154611) (lf 102258474057768) (lf 16443154611) (lf 16443154611)) (node (lf 6510321755) (lf 122604942458892) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 882780301003620360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164982626875817996) (lf 1080966176089964602) (lf 8117450201319434911804) (lf 10478164982626875817996)) (node (lf 35738222026797) (lf 98960341893164) (lf 35738222026797) (lf 35738222026797)) (node (lf 1597603) (lf 909832139498405930) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 7231970430594467725324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1098979471933243428) (lf 1543577607)) (node (lf 30239724199943) (lf 8855364976076177129488) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044945627757707400) (lf 963880283634581558) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 70926084186193) (lf 1099000917913403462) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85771571798154) (lf 819744752580083736) (lf 846767996659007526) (lf 85771571798154)) (node (lf 16040452267) (lf 1008892084880736284) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 122607492390962) (lf 14430134419) (lf 14430134419)) (node (lf 16443580601) (lf 846751500763168776) (lf 16443580601) (lf 16443580601))) (node (node (lf 5838921751) (lf 123158389325868) (lf 945853783786258482) (lf 5838921751)) (node (lf 100617327796375) (lf 963869282075574312) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 122607894986788) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 8560280116893024223240) (lf 2105473) (lf 2105473))) (node (node (lf 14832345229) (lf 113263121031246) (lf 1098981670956924988) (lf 14832345229)) (node (lf 68723570810925) (lf 1008908577555300396) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1004411580500721714) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 891789697402585100) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 108857557303332) (lf 22541666164741)) (node (lf 31338833174537) (lf 1080947480969150488) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241787979) (lf 9298140900131284402234) (lf 6241787979) (lf 6241787979)) (node (lf 16846332147) (lf 6376063056) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 878300893853155356) (lf 1044926379995103270) (lf 7600842263877932630150)) (node (lf 92484965266054652776169490) (lf 8264952078723155656732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 122604673957896) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 8560036922513145774088) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092911641) (lf 837768497676632116) (lf 8560136028093227171896) (lf 48932092911641)) (node (lf 35737953443865) (lf 113254932676648) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555800657) (lf 120959097602084) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260675) (lf 76973061996556) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 981902379597906006) (lf 945863681135755332) (lf 1826977)) (node (lf 516155) (lf 1008919572671741996) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 105015709204536) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 1044912086343942156) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 828755793682972708) (lf 1204357)) (node (lf 6509830161) (lf 79167790317584) (lf 990907372917112912) (lf 6509830161)) (node (lf 1459221259480481796) (lf 8264979113515059462196) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 909834883244310596) (lf 16846250187) (lf 16846250187))) (node (node (lf 900803498022609028) (lf 3539325) (lf 134148203937828) (lf 900803498022609028)) (node (lf 129204361715851) (lf 8264952076524132401176) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 963883583377424462) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 14966161496) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237139) (lf 102265520603176) (lf 882798992701292586) (lf 1237139)) (node (lf 64325524299827) (lf 8855364982673246896156) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 828737105475076104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 945857082723811384) (lf 10537361547)) (node (lf 138001394393243) (lf 1135026961187029032) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 990896932522786854) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 9002812825677532119052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 97863783039012) (lf 4630585349)) (node (lf 29140078370853) (lf 900818891184701456) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151111) (lf 8855364995867386429492) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 122608700719172) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 1080953530431176720) (lf 6936804525309719674918) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 8265069170114444247064) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412305) (lf 8855419053356566134862) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023639) (lf 7231754255613330292744) (lf 2023639) (lf 2023639))) (node (node (lf 1286297) (lf 98966985670700) (lf 828760193877082162) (lf 1286297)) (node (lf 16443220149) (lf 117653515894824) (lf 16443220149) (lf 16443220149)) (node (lf 6241869853) (lf 1044912086343999500) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 909801896888844296) (lf 2105567) (lf 2105567))) (node (node (lf 10478164998020239958028) (lf 13423370304) (lf 8117477222917199183932) (lf 10478164998020239958028)) (node (lf 33539064504349) (lf 1008905279020367916) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852597349) (lf 1004418177033715754) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8560136003903971360780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 103359462211620) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 702645107438092312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 111063492919370) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 109964250251288) (lf 882796792335859750) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 819740897712635932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 105012487553032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753999134904) (lf 74772159692808) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14429659287) (lf 837765199141748782) (lf 97863783284786) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 1135006070465789992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 107764957872164) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 747674506507878412) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 123158725419104) (lf 909834882237677636) (lf 270363)) (node (lf 95509714816837451367415836) (lf 113254932676652) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986798663) (lf 1004418177570586674) (lf 7986798663) (lf 7986798663)) (node (lf 3162419) (lf 7748542315054057996300) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 111056043720740) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 819738698689380376) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 113263120072768) (lf 7315480645) (lf 7315480645)) (node (lf 16577880243) (lf 12818677840) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 878304192388087836) (lf 9002812842170206535722) (lf 82209907356971112272592904)) (node (lf 102816619602099) (lf 7600896313666168111132) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 1044940126038065160) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 7231889363602151653384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573028832560988168) (lf 927840490224205876) (lf 882806687403638840) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 131948912050216) (lf 12416639157) (lf 12416639157)) (node (lf 106390194929471083827036192) (lf 7248535588) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 7231871351402665394188) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 1098986069003436100) (lf 1826971)) (node (lf 1564855) (lf 1008923970718318636) (lf 1564855) (lf 1564855)) (node (lf 1621357445551800360) (lf 1098983324787834936) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3350935) (lf 1044912086612508684) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 846767993437601828) (lf 90117)) (node (lf 1826959) (lf 1135030262339436640) (lf 990900776921169990) (lf 1826959)) (node (lf 11806492703664705601568) (lf 1135030259721961516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 909830485197799484) (lf 16175145189) (lf 16175145189))) (node (node (lf 110510650499207) (lf 3277173) (lf 115454224498724) (lf 110510650499207)) (node (lf 10920940896786378424328) (lf 963853888912719896) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6241787973) (lf 138551887888448) (lf 6241787973) (lf 6241787973)) (node (lf 2007157) (lf 115455096979538) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 8560118005998136262698) (lf 79724190736521)) (node (lf 133603213631667) (lf 927827290380304412) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 105012755988492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 765686710691774472) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715094462601) (lf 1008905279020490804) (lf 891813887195267128) (lf 101715094462601)) (node (lf 33539064487979) (lf 123158724870184) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668512) (lf 1004406082137194534) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 747674511205515276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3457359) (lf 93463857414180) (lf 1335431)) (node (lf 10805780625) (lf 963849490866176016) (lf 1044956066809086032) (lf 10805780625)) (node (lf 56630687948871) (lf 981883680853590068) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 945863686705791044) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 734172510832263184) (lf 6789167522324991524902) (lf 2885902347)) (node (lf 1053944578863022218) (lf 900822190256504856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 1080981571735781462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 120953527591004) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 113260637044776) (lf 909820590465564714) (lf 14161207443)) (node (lf 64325524299813) (lf 9298140883638609985564) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407790235) (lf 76972189941772) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056879) (lf 8117414143935113560072) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 109964250529850) (lf 1098979471933505592) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 819750793317302316) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 91266713640998) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 828739302619283468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3490139) (lf 909828284765110308) (lf 1122437)) (node (lf 88255274414894044227608610) (lf 963880281084444688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 8265123228703135580212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 122608834707526) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020136461) (lf 107212584583192) (lf 8560118003799113007142) (lf 3020136461)) (node (lf 1433647) (lf 9298167903037351002136) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 8117197971152999383048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1482909) (lf 13086752812) (lf 846774592386596914) (lf 1482909)) (node (lf 93696104730989123407855638) (lf 109962840096808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 1099000914021089292) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 990866690986868744) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 119859854393408) (lf 1098981670956695612) (lf 121506572230797)) (node (lf 35738221977645) (lf 109963377033260) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 122606955888682) (lf 7852564549) (lf 7852564549)) (node (lf 3195179) (lf 7748515293456293724172) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1098981670956531748) (lf 13355835527)) (node (lf 1035927981531652258) (lf 83565836828696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314768011) (lf 1080966172667019322) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 1044957722653294666) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 1008913529116033048) (lf 909818391442309158) (lf 11745239183)) (node (lf 16107552912) (lf 963856087935975452) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 860290892048072712) (lf 1728709) (lf 1728709)) (node (lf 8389615707) (lf 1098953083654012936) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 927837191689322542) (lf 9003001997752602951730) (lf 14429905047)) (node (lf 31339772813337) (lf 1080963973643681832) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 12818448420) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 882782497342259212) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 963883580894396494) (lf 909834884116725828) (lf 778267)) (node (lf 103916332548252) (lf 113263120072748) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257831) (lf 122607492759602) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 945832893065330700) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 91264834125860) (lf 155655)) (node (lf 2214830097) (lf 684626310882066448) (lf 111057922818122) (lf 2214830097)) (node (lf 614467) (lf 1008916279371497518) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 122608163684412) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370117) (lf 3449251) (lf 7248412708) (lf 110511187370117)) (node (lf 58827831894059) (lf 1134990677302935576) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241787917) (lf 1080977167783411776) (lf 6241787917) (lf 6241787917)) (node (lf 13724936101522781798452) (lf 122609640243282) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940489) (lf 1008913529384468508) (lf 846770193803214890) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 927851484870721564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 189122443157590) (lf 860280996711710732) (lf 189122443157590) (lf 189122443157590)) (node (lf 114852675792889672121417788) (lf 9002812823478508863496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302635278472) (lf 100066497396790) (lf 909828287046959160) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 1080977167783411752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1004411579695415334) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 7305676342096147333132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3227987) (lf 93465736462372) (lf 1597579)) (node (lf 303139) (lf 810727101253910544) (lf 1099005860212703312) (lf 303139)) (node (lf 12027736550504384708614) (lf 927851486481334324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630956) (lf 122608700555332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 837759150552727568) (lf 765703201487142950) (lf 11476770955)) (node (lf 59926403964965) (lf 1080947480969347096) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998050958) (lf 1135026966287581274) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 127558314983528) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537345171) (lf 123156241842216) (lf 93465736773674) (lf 10537345171)) (node (lf 12416622771) (lf 95660598984744) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029609626) (lf 1004418175020449804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 7453367386077380771848) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 981886984287633466) (lf 7453367414664683094076) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1008901980485435436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 882810541734133802) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8560117989505461846028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3408225) (lf 990893079265738788) (lf 1613957)) (node (lf 1368103) (lf 1135017066924834832) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 109963377115190) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855513644349823500462) (lf 1044943972181205062) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 810737553325326360) (lf 846767995316830246) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 109961632088092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 9298167939321234718810) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577798329) (lf 765686706262540296) (lf 16577798329) (lf 16577798329))) (node (node (lf 3691192343) (lf 117658683621420) (lf 891810588123512882) (lf 3691192343)) (node (lf 135802102669491) (lf 98960341893160) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 105015306240036) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 945830695786921992) (lf 1958111) (lf 1958111))) (node (node (lf 14832378013) (lf 131954482479168) (lf 8560280145480326545468) (lf 14832378013)) (node (lf 68723839311917) (lf 102258876825644) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 1004406082942500914) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 882782500026875916) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 107758045659172) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 109961363652632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 8265069188806141919290) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 115455096930384) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 85764860043292) (lf 1044926379995037734) (lf 11745222791)) (node (lf 32439284441139) (lf 1134992876326191132) (lf 32439284441139) (lf 32439284441139)) (node (lf 2007261) (lf 1004410478170505224) (lf 2007261) (lf 2007261)) (node (lf 16980599019) (lf 747672310303211528) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945346057) (lf 1080959579020197934) (lf 846777890384609336) (lf 48929945346057)) (node (lf 35737953542185) (lf 1080966172666970152) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 122609640030244) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 76971719819276) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 1044942872669454404) (lf 1319063)) (node (lf 1135011022429913244) (lf 131954818023468) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 1004411580903374904) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 76973062357004) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 91266713174052) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 702640709391581200) (lf 990902975944425546) (lf 4362346521)) (node (lf 1663171) (lf 7896026217641687826484) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1099000917242314812) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3391869) (lf 120952453791780) (lf 900799099506311300)) (node (lf 90068884532266470469812234) (lf 900818891721572376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315431437) (lf 1080987063388209216) (lf 7315431437) (lf 7315431437)) (node (lf 1675407238955302964) (lf 127556167467096) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1204243) (lf 95668450738216) (lf 882798990822244394) (lf 1204243)) (node (lf 31339638579237) (lf 1135017067730141212) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 860290892316508172) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664395965) (lf 828737104132898824) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959644179) (lf 963877534855512118) (lf 1044936275599687736) (lf 3959644179)) (node (lf 138001394393267) (lf 1135024762163740712) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 122606687223846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 8560054939110678544396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3178841) (lf 909824986230177828) (lf 1089541)) (node (lf 1368227) (lf 1008885487811002384) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1135017069340753972) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 1044957722250641476) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 927831143100301328) (lf 6936777503711955402790) (lf 11476885643)) (node (lf 33538124849165) (lf 1008916277895102488) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 8265105228598277226574) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 6124949611188743929864) (lf 7986667575) (lf 7986667575))) (node (node (lf 1482899) (lf 138549404860456) (lf 1044928579286925354) (lf 1482899)) (node (lf 12685090997) (lf 4295327784) (lf 12685090997) (lf 12685090997)) (node (lf 68725987057755) (lf 990896930777956364) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 891787498379329544) (lf 2105595) (lf 2105595))) (node (node (lf 10478164998020239958042) (lf 1135009371618508858) (lf 8560172059089269456956) (lf 10478164998020239958042)) (node (lf 35738222026781) (lf 109963242799148) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 909820589593149482) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 7453331359479384997900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 882808885621522468) (lf 2617319431)) (node (lf 56628540203047) (lf 8043744265628499492880) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 1008916279908368438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111225898279995991999184976) (lf 111057050402890) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771370446980) (lf 837759151089598488) (lf 9002857875967457067046) (lf 85771370446980)) (node (lf 11745419407) (lf 1134992876326158364) (lf 11745419407) (lf 11745419407)) (node (lf 16309248211) (lf 107764958093380) (lf 16309248211) (lf 16309248211)) (node (lf 17248886969) (lf 882780298319003656) (lf 17248886969) (lf 17248886969))) (node (node (lf 10268893331) (lf 131952334995500) (lf 97862441107506) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 981883680853491752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 105015977410596) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 990866692060708872) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832607389) (lf 117661167280214) (lf 7453376426261984362564) (lf 14832607389)) (node (lf 68723570810909) (lf 1080966172666970156) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8560181039900245147660) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 990900775847247908) (lf 22541666230281)) (node (lf 57728185999399) (lf 1134990677302902808) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529803) (lf 8855446063959214129210) (lf 7315529803) (lf 7315529803)) (node (lf 16443662547) (lf 14965997648) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 819744752848519196) (lf 91266713583654) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 9297969746852769595420) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106587207) (lf 1004418174752014344) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 747672312182259720) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846089) (lf 98966985769012) (lf 846777892263657528) (lf 48932092846089)) (node (lf 11511025036863824265240) (lf 117653516058664) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 106389051217826615441096736) (lf 120952655151140) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 1098955282677268492) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 107759388000324) (lf 1269911)) (node (lf 516151) (lf 1080977167783411756) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 122607895248952) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506491) (lf 76973062422540) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 846770192460890148) (lf 1335429)) (node (lf 6510092321) (lf 810727101253877776) (lf 1098993765584617552) (lf 6510092321)) (node (lf 15369576645) (lf 9297996781644673400884) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 1004413780731969604) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3359103) (lf 1044956066809085988) (lf 1138699)) (node (lf 129205167022219) (lf 8855247886883911794712) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139655) (lf 1008919579651211342) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549875) (lf 134153237332056) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269907) (lf 10939269160) (lf 9002893906963499352106) (lf 1269907)) (node (lf 64324987412517) (lf 8043744272225569259548) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 1004410478438940684) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 9002839845076273135624) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 945857084065988664) (lf 12550643867)) (node (lf 102816351084699) (lf 1080987063388209192) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1004423674323501094) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 6936804511016068513804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 1098976173398310948) (lf 2483134469)) (node (lf 24741763391493) (lf 7600869285471334072336) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486466157489772093634) (lf 8043744285419708792884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 1098986074036666436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 1134996725959720976) (lf 7231952430489609371686) (lf 1155085)) (node (lf 11068316684945203691532) (lf 8855364980474223640600) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843434513) (lf 9298140911126400680014) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023607) (lf 7305541231908302716936) (lf 2023607) (lf 2023607))) (node (node (lf 1253509) (lf 98960543219756) (lf 8117396152626348228658) (lf 1253509)) (node (lf 1098981675520925874) (lf 119852807585832) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 1044957718492545036) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 909801897425715208) (lf 2105535) (lf 2105535))) (node (node (lf 10537361549) (lf 113260637044800) (lf 909830486070214716) (lf 10537361549)) (node (lf 68723570860085) (lf 1080962874132037676) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258181) (lf 105014769680426) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 846753703007846412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 103359999082532) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 702645107706527768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 8855446061760190873654) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323209296) (lf 122609103208522) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 963859940656201752) (lf 882796793678037030) (lf 5301739535)) (node (lf 16174669969) (lf 837755296490553372) (lf 16174669969) (lf 16174669969)) (node (lf 14832787653) (lf 122604673597448) (lf 14832787653) (lf 14832787653)) (node (lf 135256306679992) (lf 74772696563720) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12282159251) (lf 95668450885678) (lf 1098976173398556722) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 837769590141796392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 122608700391460) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 765688905285795852) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 123158725681248) (lf 7748542345840383574084) (lf 270359)) (node (lf 103916399665309) (lf 117653516058668) (lf 103916399665309) (lf 103916399665309)) (node (lf 6912794663) (lf 105015306551346) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 909804096448970764) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740061028098481635332) (lf 3506545) (lf 111056580591652) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 837753097467297816) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 117661166649408) (lf 5033730061) (lf 5033730061)) (node (lf 16846315731) (lf 7248535632) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389073414974177288) (lf 89620667170844) (lf 6936804527508742930474) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 8264979100320919928860) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 105012488142856) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 7305676339897124077576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 963869287243235380) (lf 882806687940509752) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 138546787123240) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668572) (lf 14966161444) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 7305658327697637818380) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 909835983628353606) (lf 1237135)) (node (lf 1564847) (lf 1080981565829988396) (lf 1564847) (lf 1564847)) (node (lf 1621357445551783976) (lf 1099000916973879352) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3375425) (lf 1098955282677858316) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 882796790993436708) (lf 155653)) (node (lf 8191210140627507527822) (lf 1135030264486920288) (lf 1044943972449714246) (lf 8191210140627507527822)) (node (lf 11806492703664705568800) (lf 1135039055815114796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388489) (lf 103360469008444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187370119) (lf 3309941) (lf 5906235428) (lf 110511187370119)) (node (lf 1400875) (lf 981868287690637336) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 963883575726948416) (lf 7315529797) (lf 7315529797)) (node (lf 68727329415221) (lf 990907373118521426) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956877) (lf 981874339434151964) (lf 828755797172748330) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 1008892084880932892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 122604942032908) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 6789203534629336137736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805780617) (lf 1008913530995081268) (lf 891813888537444408) (lf 10805780617)) (node (lf 33539064422427) (lf 131954818023464) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 882810541465698342) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 6789167508031340363788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3490127) (lf 93464394285092) (lf 1597575)) (node (lf 15100813465) (lf 1008885487810969616) (lf 120953527566416) (lf 15100813465)) (node (lf 12027736550504854511682) (lf 1008905279020466228) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 945863680263340100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 89619861667856) (lf 6936741474914936373286) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 8264979098121896673304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 1135024767264325718) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007269) (lf 122610311331932) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 117658683621416) (lf 93464394596394) (lf 12013756563)) (node (lf 11363716799950966136882) (lf 8855446047466539712540) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675210) (lf 122604942393356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 8560136001704948105224) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 990893080339775544) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 837765192095219756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 122606687453222) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7748461250260765179916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 101160438923300) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 981894679593959440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 8855446060660679245876) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 89620398571544) (lf 828753598149492774) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 85764860084252) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 1482885) (lf 13423108140) (lf 9002857882564526833714) (lf 1482885)) (node (lf 93696104730989123407757334) (lf 1008901980485435432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861148) (lf 122606686879780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 1044909887320621064) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 123156241842240) (lf 1044938474623008828) (lf 121508719730843)) (node (lf 35738221977629) (lf 963870381587218476) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 1099000916034355242) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 882782498684698636) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 891820483057057828) (lf 11208417415)) (node (lf 1035923583015338118) (lf 810731499300388888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 1135009369000771642) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 111063493083210) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 945847186716491814) (lf 13892722831)) (node (lf 16107552912) (lf 981870486713892892) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 1004406080123928584) (lf 2007251) (lf 2007251)) (node (lf 8389615675) (lf 6272640657369000624136) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 963865988708352046) (lf 9003056040948131495986) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 102258876825640) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 6375997476) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 891789696731217932) (lf 2105585) (lf 2105585))) (node (node (lf 188431) (lf 981897979403911246) (lf 945863679390908484) (lf 188431)) (node (lf 138551150198964) (lf 117661166649388) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 76971720179724) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 91265370996772) (lf 155659)) (node (lf 4362346525) (lf 684626311150501904) (lf 945866979670638666) (lf 4362346525)) (node (lf 680003) (lf 8265123225404600696878) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 990895278490615868) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 3187075) (lf 134148203872292) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 900815593186639896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315529741) (lf 981902372551442496) (lf 7315529741) (lf 7315529741)) (node (lf 1675407238955417652) (lf 1099000918718709842) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 10805715085) (lf 1134996726765027356) (lf 846770194340085802) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 981894680399265820) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189121973370904) (lf 860285394758287372) (lf 189121973370904) (lf 189121973370904)) (node (lf 114852565098911132447113276) (lf 6936804508817045258248) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 109963377926198) (lf 945857082321141816) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1135020364117164072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 909832139229970470) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 7453250294686092181516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3277139) (lf 1098971775351734308) (lf 1335443)) (node (lf 319523) (lf 79169132527632) (lf 134148204101712) (lf 319523)) (node (lf 118211393167559) (lf 963880283500363828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 89619861864464) (lf 765703202024013862) (lf 13624254603)) (node (lf 33538124898317) (lf 1134990677303099416) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998018190) (lf 1080987069293920352) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 134148204101727) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253523) (lf 123151745310760) (lf 1098971775352045610) (lf 1253523)) (node (lf 12685058227) (lf 98959536521256) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956382669815962) (lf 105012756414476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 882780299124572168) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 882808886426894396) (lf 51131384569869)) (node (lf 1548349) (lf 819754091852234796) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 828739304498331660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1044936275599491108) (lf 1105927)) (node (lf 30239724216359) (lf 8043708236831480463376) (lf 30239724216359) (lf 30239724216359)) (node (lf 127556839325892) (lf 1008906378532094006) (lf 127556839325892) (lf 127556839325892)) (node (lf 1974385) (lf 108858899685446) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 810731500307120152) (lf 8117414160427787976742) (lf 702640716170477700)) (node (lf 11745452199) (lf 963856087935942684) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 9298239996915272777818) (lf 14698602707) (lf 14698602707)) (node (lf 17248985321) (lf 801715503818375176) (lf 17248985321) (lf 17248985321))) (node (node (lf 5838675991) (lf 119857706909740) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 101717107859607) (lf 109963242799144) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 122607492284452) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 1044909887320686600) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 138549404860480) (lf 990895279363031100) (lf 103914654638221)) (node (lf 68723839311901) (lf 109963645501484) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 882810542271004722) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9002893890470824935436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3244397) (lf 107759387836452) (lf 1122313)) (node (lf 22542605918217) (lf 981868287690604568) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 8265105217603160948794) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 122609640030288) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 89620667007004) (lf 91266713518118) (lf 13892706439)) (node (lf 30240126951443) (lf 6862999529118679597084) (lf 30240126951443) (lf 30240126951443)) (node (lf 2007237) (lf 1004411577682149384) (lf 2007237) (lf 2007237)) (node (lf 16980599003) (lf 747672310840082440) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338296188937) (lf 1135002774548742190) (lf 846777890921480248) (lf 31338296188937)) (node (lf 35737953542169) (lf 1135009369000722472) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 12818513956) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 990868890009763852) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 107759387934788) (lf 1319055)) (node (lf 138551150149788) (lf 138551887888428) (lf 138551150149788) (lf 138551150149788)) (node (lf 15503777959) (lf 105015709139000) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 1098955282677628940) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1098969576328445988) (lf 1106053)) (node (lf 6509830169) (lf 702640709660016656) (lf 1044946171472969802) (lf 6509830169)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 3416479) (lf 127550328864804) (lf 900803497552822404)) (node (lf 102816082649227) (lf 7600869289869380583448) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628045) (lf 1135030259721961536) (lf 7315628045) (lf 7315628045)) (node (lf 16980549875) (lf 12818677848) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 98966985670696) (lf 882798991359115306) (lf 5570256915)) (node (lf 64325255864371) (lf 8043708243428550230044) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 1004406080392364044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 8117396129536604045320) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 101162318168120) (lf 6107389979)) (node (lf 103916399583387) (lf 1008926169741606952) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 1004418176765280294) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 765688909715030028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3211609) (lf 97861903990820) (lf 872488965)) (node (lf 1400995) (lf 1080943082922672144) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 7896134304032744914996) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 107764958199876) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 801731998506172454) (lf 13624369291)) (node (lf 59927477723173) (lf 1080973871933161496) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465169) (lf 8855401038958056620110) (lf 5436465169) (lf 5436465169)) (node (lf 2023667) (lf 6272523563778688778248) (lf 2023667) (lf 2023667))) (node (node (lf 10537345157) (lf 138551552344104) (lf 6936804531906789441586) (lf 10537345157)) (node (lf 134702859493557) (lf 13422133288) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 891787498916200456) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 1135014320964337722) (lf 882808888305942588) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 927840484519739436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1004413778987139114) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 846753701128798220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 891816085010481188) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 8265105194513416765456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325832) (lf 8265069186607118663734) (lf 127556839325832) (lf 127556839325832)) (node (lf 13577380161132323242088) (lf 122609103142986) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 89620398735384) (lf 7453367402570055188518) (lf 85771571798148)) (node (lf 16040452263) (lf 783712100156801052) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 12818677855) (lf 14698569875) (lf 14698569875)) (node (lf 140753999134952) (lf 891787497707962376) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10268893319) (lf 138549404860460) (lf 990889780731052082) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 1008905279020367912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 103360468844580) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 1044909887589253128) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 117661167542358) (lf 891820483728162884) (lf 121508719730829)) (node (lf 68723570745373) (lf 1135009369000722476) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 97862910869554) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 891789699281633292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 1044943972181000228) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 783709901133545496) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436432397) (lf 9298167921729048674362) (lf 5436432397) (lf 5436432397)) (node (lf 16443662515) (lf 120952655151184) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 878301993364799516) (lf 8560280133385698639910) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 837755296893321244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 74773166751752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 6789167505832317108232) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 107214463828020) (lf 9002857885863061717048) (lf 10330428900450345598984)) (node (lf 11511056563710483300376) (lf 119852807749672) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 106390194929471084095537184) (lf 122610311200804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 6272640659568023879692) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 990899677409542212) (lf 1269903)) (node (lf 516143) (lf 1135020364117164076) (lf 516143) (lf 516143)) (node (lf 13282160193960349040680) (lf 101162318291000) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178813) (lf 8560280119092047478796) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 882798990016725028) (lf 1597573)) (node (lf 10805813401) (lf 79169132494864) (lf 127550328864848) (lf 10805813401)) (node (lf 13490495621) (lf 109963242897460) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 107757508788287) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3383707) (lf 120953527566372) (lf 2885787659)) (node (lf 837765199679471754) (lf 9297969744653746339864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 1080977173689270350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662517) (lf 134155384815704) (lf 16443662517) (lf 16443662517))) (node (node (lf 1466515) (lf 13086752808) (lf 8560181056392919564330) (lf 1466515)) (node (lf 33538930286629) (lf 8265105201110486532124) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733373595) (lf 1004411577950584844) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054572732) (lf 7231970428395444469768) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 990893079266000952) (lf 14698127515)) (node (lf 138001260109995) (lf 1135030259721961512) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 1044926379995160614) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7231952416195958210572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 846777889042399268) (lf 4630618117)) (node (lf 55528357437477) (lf 8855247882485865283600) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 8265105214304626065460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 1098986069003329604) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 1135014318145765392) (lf 828753596270444582) (lf 24740957921293)) (node (lf 11068532865973856059428) (lf 8043744270026546003992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7584096337) (lf 8855446074954330406990) (lf 7584096337) (lf 7584096337)) (node (lf 16577880279) (lf 7453115184498247565320) (lf 16577880279) (lf 16577880279))) (node (node (lf 1482905) (lf 100066497314860) (lf 828760195219259442) (lf 1482905)) (node (lf 1499191) (lf 123151745122344) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 105012756578316) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 909801898767892488) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 113262784528448) (lf 990895278289190972) (lf 12684861595)) (node (lf 33539064438813) (lf 1135006070465789996) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 122606955724842) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 7305793435686459179020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 990895278289027108) (lf 11208302727)) (node (lf 100617059360903) (lf 702645109048705048) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 109963645550650) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132188991568) (lf 990902975072010314) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301985295) (lf 963877532842246168) (lf 891803991053746214) (lf 5301985295)) (node (lf 1425552) (lf 85766202294300) (lf 1425552) (lf 1425552)) (node (lf 16443482323) (lf 1004393985495842824) (lf 16443482323) (lf 16443482323)) (node (lf 140753999036600) (lf 990866690986508296) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14429642899) (lf 107214061174830) (lf 9002956961756329164850) (lf 14429642899)) (node (lf 1515577) (lf 100059853537320) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122608834625572) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 801717702841630732) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 131954818441328) (lf 909834882774548548) (lf 270351)) (node (lf 139100906021045) (lf 123151745286188) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040927463) (lf 122607492595762) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 8117477196528920117260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098951421958) (lf 3539313) (lf 1044946171204288548) (lf 9740061028098951421958)) (node (lf 57728185999369) (lf 83567179038744) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628107) (lf 119860189937728) (lf 7315628107) (lf 7315628107)) (node (lf 16846315699) (lf 14966161488) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728588) (lf 107212853215260) (lf 7231952432688632627242) (lf 10035389081661512728588)) (node (lf 133602945179827) (lf 8855274910680699322396) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 74774039224328) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 7453250292487068925960) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774792) (lf 963869282075697204) (lf 8117450199120411656248) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 113263120072744) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095008) (lf 134153237332004) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178761) (lf 747674509326467084) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 1080983770423492698) (lf 108857557385286) (lf 1564823)) (node (lf 11806208975238779568160) (lf 1135024762163740716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 882810542942093372) (lf 16175145191) (lf 16175145191)) (node (lf 3408193) (lf 765703198936973348) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 891803990382395428) (lf 286725)) (node (lf 1318945) (lf 1135039058432458864) (lf 990902974870585418) (lf 1318945)) (node (lf 565315) (lf 6862999539014284247086) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 1004418178241675324) (lf 15638241481) (lf 15638241481))) (node (node (lf 84122371432581) (lf 3342709) (lf 120952453726244) (lf 84122371432581)) (node (lf 32438747504683) (lf 1008889885857513496) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436383245) (lf 981897974504865856) (lf 5436383245) (lf 5436383245)) (node (lf 68727329300533) (lf 1044950569250971730) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956873) (lf 981891931620196380) (lf 7231970447087142141994) (lf 9731956873)) (node (lf 8929061901273753084066) (lf 1080949679992602652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 860278797688422412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 801715505831755784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416458905) (lf 1135014320561684532) (lf 909828285167910968) (lf 12416458905)) (node (lf 32439015923739) (lf 138551887888424) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 882796792805621798) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 6936741460621285212172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3162451) (lf 990885382684229668) (lf 1204363)) (node (lf 15100813457) (lf 1080943082922639376) (lf 1098999263142838352) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 1080962874132135988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194605) (lf 1004418178778546244) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 89619861700624) (lf 7231889380094826070054) (lf 9597722763)) (node (lf 33538124898341) (lf 109961363849240) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998051014) (lf 1008926176720978010) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547829) (lf 1098999263142862940) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 119857706909736) (lf 990885382684540970) (lf 14161240211)) (node (lf 11363716799950966136868) (lf 9298167905236374257692) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191345281055680184474) (lf 945860934504169484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 846751503984590856) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 963872585778118714) (lf 1044936275868319800) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 95661806960684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1099000915765919782) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 828739303156154380) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1155205) (lf 3318163) (lf 945857082320945188) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 1008916277358231568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 9298167918430513791028) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 108858027212870) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 107212584615960) (lf 7231970444888118886438) (lf 86321394720907)) (node (lf 61026049810471) (lf 837755296490520604) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 8855446079352376918102) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896681) (lf 630578721870413832) (lf 16577896681) (lf 16577896681))) (node (node (lf 810733705035399300) (lf 13423370284) (lf 882803388868755506) (lf 810733705035399300)) (node (lf 101717107957927) (lf 819754091852234792) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 105014769303588) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 74774039101448) (lf 2023647) (lf 2023647))) (node (node (lf 10805813389) (lf 123158389325888) (lf 103361341489212) (lf 10805813389)) (node (lf 68723839311925) (lf 1008906378532012076) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 860288695843356722) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 8117450174931155845132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 909834881834975268) (lf 13355901063)) (node (lf 1035927981061849222) (lf 819738698689347608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1008916280176803898) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 111057922941002) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 89620666974236) (lf 91265371340838) (lf 11745222795)) (node (lf 1966224) (lf 1008892084880769052) (lf 1966224) (lf 1966224)) (node (lf 16443482309) (lf 882810539452432392) (lf 16443482309) (lf 16443482309)) (node (lf 8255135803) (lf 6789149491433807593480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 981880387217866798) (lf 1098976173398786098) (lf 1253401)) (node (lf 35737953558553) (lf 109963645501480) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 14965932068) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 909804095509135372) (lf 2105569) (lf 2105569))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 107758045757508) (lf 86441664369572614215221262)) (node (lf 1135011022429913244) (lf 119860189937708) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 990868890010124300) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 990883183660941348) (lf 548875)) (node (lf 6509830173) (lf 900803498021683216) (lf 111057922883658) (lf 6509830173)) (node (lf 1614019) (lf 6863008549512073887796) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 105015977803836) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 3219847) (lf 115454627168292) (lf 684626317392527492)) (node (lf 90068884532267570048622626) (lf 6715425574329711493144) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7315628101) (lf 1135024762163740736) (lf 7315628101) (lf 7315628101)) (node (lf 1675403390463279156) (lf 120959097602136) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10805715081) (lf 1135014318951071772) (lf 8560136020396645777450) (lf 10805715081)) (node (lf 1482805) (lf 1008916278163537948) (lf 1482805) (lf 1482805)) (node (lf 189122443157528) (lf 1004400582834143244) (lf 189122443157528) (lf 189122443157528)) (node (lf 114852675792886373586534460) (lf 7231952413996934955016) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 109964250497078) (lf 101160975990840) (lf 3959660571)) (node (lf 103916399648939) (lf 1008923970718318632) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 765688907835981836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3342675) (lf 828760191729549348) (lf 1597587)) (node (lf 352291) (lf 109960826814480) (lf 134148204101720) (lf 352291)) (node (lf 127007486189767) (lf 1008916279774150708) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 1004423676336767044) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 107212047908880) (lf 8560054953404329705510) (lf 11476787339)) (node (lf 59927477723179) (lf 927851484602286104) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1135030264822464608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 134155384815724) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147990675) (lf 123158389325864) (lf 93465736839210) (lf 12147990675)) (node (lf 134702859460787) (lf 100059182366760) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810525) (lf 76972190007308) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 882780299661443080) (lf 909407) (lf 909407))) (node (node (lf 10478020867438799962124) (lf 1008913531397734458) (lf 882808886963765308) (lf 10478020867438799962124)) (node (lf 35738222026805) (lf 837768490630152236) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 1004411579963850794) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 9002839847275296391180) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 101162317971492) (lf 1006706695)) (node (lf 56628540153895) (lf 8265069165716397735952) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514207752328) (lf 1135007169977516086) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722695761) (lf 122608834936902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79174300680324) (lf 878300893584719896) (lf 8560136018197622521894) (lf 79174300680324)) (node (lf 11745452175) (lf 981870486713860124) (lf 11745452175) (lf 11745452175)) (node (lf 16309215443) (lf 9298240000213807661152) (lf 16309215443) (lf 16309215443)) (node (lf 17248985273) (lf 828737101985251336) (lf 17248985273) (lf 17248985273))) (node (node (lf 3691175955) (lf 123156241842220) (lf 9002920932959310135346) (lf 3691175955)) (node (lf 135802102669479) (lf 927840484519739432) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 105015708942372) (lf 14832853149) (lf 14832853149)) (node (lf 9445859000902036996286) (lf 74774039166984) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12684861581) (lf 138551552344128) (lf 1044938474891575356) (lf 12684861581)) (node (lf 33538661785629) (lf 927843783054671916) (lf 33538661785629) (lf 33538661785629)) (node (lf 134155989721284) (lf 1004410480989077554) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359023) (lf 7453376395475658784780) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271621) (lf 3260781) (lf 108857020432420) (lf 13745036271621)) (node (lf 57727112241189) (lf 1008889885857480728) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436432453) (lf 8855419042361449857082) (lf 5436432453) (lf 5436432453)) (node (lf 16577896691) (lf 12818514000) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 85766403620892) (lf 1098969576328790054) (lf 13892968591)) (node (lf 32439284424723) (lf 810733699129049116) (lf 32439284424723) (lf 32439284424723)) (node (lf 134155184259268) (lf 909801897895477256) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980598971) (lf 8117315064743311228936) (lf 16980598971) (lf 16980598971))) (node (node (lf 48930482233353) (lf 819754099167117364) (lf 8117414170323392626744) (lf 48930482233353)) (node (lf 31339638497305) (lf 13422297128) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843297) (lf 14965997604) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1044912086343516172) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 1098986069003206724) (lf 1564833)) (node (lf 532543) (lf 963883575726948396) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1004418177973239864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 945832894810177548) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 801734195516096548) (lf 1138821)) (node (lf 4362346513) (lf 6641530507245635469328) (lf 115454627168336) (lf 4362346513)) (node (lf 1613893) (lf 837768491032854580) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803498022609030) (lf 3506557) (lf 7248478244) (lf 900803498022609030)) (node (lf 129205167055019) (lf 7896017195049270280216) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285802479628) (lf 1135039055815114816) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2007283) (lf 7248535640) (lf 2007283) (lf 2007283))) (node (node (lf 5570453523) (lf 100066497314856) (lf 8117450191423830261802) (lf 5570453523)) (node (lf 33538661834789) (lf 8265069172313467502620) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 8560117987306438590472) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 1098979471933440056) (lf 10537361555)) (node (lf 138001394393259) (lf 1080983764853276712) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 122606687289382) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 801717704855011340) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 97862440861732) (lf 2483101701)) (node (lf 1466531) (lf 1134986279256424464) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 8265069185507607035956) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 107759388057668) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 9002812839971183280166) (lf 13624500363)) (node (lf 59926403915789) (lf 1135017067461705752) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 8265123242996786741326) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 6789032397843495747592) (lf 2023655) (lf 2023655))) (node (node (lf 12147990681) (lf 95668450738220) (lf 828760193340211250) (lf 12147990681)) (node (lf 16443187381) (lf 113254932512808) (lf 16443187381) (lf 16443187381)) (node (lf 8389369947) (lf 1004423672578670604) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 891787500258377736) (lf 2105583) (lf 2105583))) (node (node (lf 10478164998020038606860) (lf 13423108160) (lf 891816087560699964) (lf 10478164998020038606860)) (node (lf 33539064504365) (lf 963869282075574316) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315726437) (lf 105014769614890) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 846753701665669132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 909830483788398628) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 8855446040869469945872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127556839309448) (lf 8265105215404137693238) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577312605488510992464) (lf 1004418179181199434) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 107212584779800) (lf 882796791798988838) (lf 1171471)) (node (lf 16040452239) (lf 810733698323677212) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 1004379691844468744) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153056760913526968) (lf 909801896485879816) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12282175639) (lf 810743601377476654) (lf 1044932977064804402) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1080962874132037672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 122608163455012) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 1098953083654602760) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939724) (lf 119860190797914) (lf 891820485607211076) (lf 8117414157133615939724)) (node (lf 95509714830349899919687724) (lf 13422297132) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449927751) (lf 122607492530226) (lf 7449927751) (lf 7449927751)) (node (lf 3522863) (lf 909804095912099852) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 108858899480612) (lf 9739988966106397196292)) (node (lf 31338833158153) (lf 810731499300421656) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 9298239979323086733370) (lf 6241738821) (lf 6241738821)) (node (lf 16577880275) (lf 122610311200848) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 1044926380263669798) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 900822190524940316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038389123694614) (lf 122604674023432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250171) (lf 6936741458422261956616) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028833030774806) (lf 109964250480692) (lf 7453367412465659838520) (lf 10330573028833030774806)) (node (lf 101717107974297) (lf 123151745286184) (lf 101717107974297) (lf 101717107974297)) (node (lf 106390194929471084095471648) (lf 12818677796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 6789149493632830849036) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1044942872938086468) (lf 1564827)) (node (lf 1564859) (lf 981902372551442476) (lf 1564859) (lf 1564859)) (node (lf 1621353597059760168) (lf 122607895412792) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3277117) (lf 990868891083964428) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 891806189405683748) (lf 1138823)) (node (lf 10805813393) (lf 109960826781712) (lf 7248478288) (lf 10805813393)) (node (lf 1026930679425286276) (lf 927840484519837748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1126030764498567338) (lf 107758515519556) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033271307) (lf 3408255) (lf 127550597431332) (lf 5033271307)) (node (lf 1053944579064422562) (lf 819738699360550936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 981902379933450326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 1044956066809110620) (lf 16980549861) (lf 16980549861))) (node (node (lf 1728659) (lf 13423108136) (lf 891806191956049962) (lf 1728659)) (node (lf 64325524332597) (lf 8265123215508996046876) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 909832137485139980) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609204125884) (lf 846751502105542664) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627475) (lf 102265520652346) (lf 1044936275599753272) (lf 12550627475)) (node (lf 138001260109979) (lf 1135039055815114792) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 1044957720237375526) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 7305739392490930634764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 882806686598234148) (lf 4630814725)) (node (lf 55528894308389) (lf 900819990696345616) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 8855401024664405458996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 1099000917779185732) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946296333) (lf 734172511369134104) (lf 828753596807315494) (lf 1946296333)) (node (lf 11068532865973856059404) (lf 8265105198911463276568) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223377) (lf 9298167932724164952142) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 630578719991365640) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147990661) (lf 102265520603180) (lf 9002839868166017318962) (lf 12147990661)) (node (lf 31339772796967) (lf 131948911886376) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 76973062479884) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 945830694042075144) (lf 2056431) (lf 2056431))) (node (node (lf 14832345243) (lf 117658683621440) (lf 1044938474622943292) (lf 14832345243)) (node (lf 68723570860077) (lf 837769590141796396) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 1004423674591936554) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 7453367388276404027404) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 1044938474622779428) (lf 13355786375)) (node (lf 127005875364007) (lf 8264843990133075312664) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 927843783054721082) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 1004423676739420234) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 981891931351760920) (lf 891803992932794406) (lf 9731956875)) (node (lf 1966254) (lf 109961632120860) (lf 1966254) (lf 1966254)) (node (lf 1810643) (lf 1004400582565707784) (lf 1810643) (lf 1810643)) (node (lf 140753864818872) (lf 1044909887320260616) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12282159239) (lf 109962841055278) (lf 97863783350322) (lf 12282159239)) (node (lf 35737953558581) (lf 109963377033256) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 111057050353700) (lf 794719) (lf 794719)) (node (lf 2105597) (lf 828739301008506892) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 131954818703472) (lf 8117477227315245695044) (lf 778273)) (node (lf 139100906021021) (lf 131948912050220) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 105015306715186) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 8560199054298754662412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421956) (lf 3178869) (lf 111057922768932) (lf 9740061028098951421956)) (node (lf 10920940896786378440740) (lf 109961363685400) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241738765) (lf 123158724870208) (lf 6241738765) (lf 6241738765)) (node (lf 16309182643) (lf 134148203995216) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728584) (lf 109964250284060) (lf 828755795293700138) (lf 10035389081661512728584)) (node (lf 133603213615283) (lf 9297996768450533867548) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 122604674187272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 765686708812726280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 963877534721294388) (lf 882806689282687032) (lf 10268893321)) (node (lf 101717040857240) (lf 117661166649384) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564941984) (lf 134155384815652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 747674509863337996) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 990900775847329862) (lf 1826967)) (node (lf 11806492703664705601592) (lf 1080983764853276716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404873) (lf 1004410481660166204) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440961) (lf 801731996492808228) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p36483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b167968f4709263afa961d2c323da12447f552c3891e12547e052c19fce489424991e8a57f157c10d92b90aee4af6401885190a6214295dc3f306ca4ae610d8404a56f0fcc1268635059607941a252b5808e49cc01852b38dce06541c552b187ee1bdc957c6390e9d4ab62b385550afd4a9e2b483f70df21d3a952c04b083d4a7e3508718a53719fc0948308a53316f412352938bb6015c215528f816616942d1859f054a067c018528d84da218e91b87c180f21dfe3d68777911e1dfa288c22b048b0c8c15a82488207040c8cf85cb2559040e0818f130a2209143bb91888f6f126c8c7477b898a13ba3b7c0f305c11b7e377874e8db71b7c39a86da8edb07540694511806e4122122c76d0b36165c122840d233246842358519233a12248c744cb8ec21c52122c76d02063c4c2da929722f641248d0827b048a3e9c02485110f6a1dec41784cb231d144691b82b501a6073c8b644cb8c9e166c2cb876d08d614442da859d0f5a1dbc43185f50b1a174c2ea9183217e01a401881130912467428c84cb23311dce13d92368edb02b42c8cfa723420916246918e82074a648d1859d0b3616642ca8df10206007c013809b048a16342c785910cce19a48cc9139251e45ec82491a1251a1ddc8c480b7015a44047d3803b25261eac3b687b70f820a4c3b98381217e0c34137833d04b6015c8c18447088213ec27c83588eef1ddc8d0528fa536040a122d1a1209209143bbc473231d09162f892990b9e040c94691a30b6a46240568fa70076091485f87730f821db43d5929325460c6c89c47738206462405b91010c224a34115809b003e16742ca829105860992122c103015a3e9c01d80b7220218442f892990b9e4a3411585b50baa09bc91b87ab0eda215c2c9840d09c64662081d29923460914824928f0b3a166c3bb917b008a00c408e91390cd216d48d0929f0ee608ac6f88df325463e9c12182b5020645b294fd049048a16742ca8df11be609bc94f90bea54708ac01d82b704911dce3d8877311061a4437f84e923394a3e2ce859b063644e4021811d00611dde94787b30eee203c824803f080e4a92947d049007e08ac12285b5048e0924947910105523e9c94ec041254d49761158323054e0922081c109039e49cc08180ca848b0914824803b1f4e468492e929d22d949769519101048a017c8c185d300ba42fc026802120920abc3088003045a4a648d185b50b3a1664137832304861eac3b687b70f821f6412d829324ba0cf41c0830d22714a8e02e90bf045a4a648d185b5209209bc19191a125460ad412152a9819606ec0e38204848b4aa402e8245217d4ab68bd9297a52e4682436c88910d94aae2498fa6a53b016c02c80151be237cc94e4109839a0424065529d8216032c0e681c1040909161169299234616d42ce8597209246841378245048e0aac15a831b253a4402954d0490042013402f918323421eac3b688570f821edc02e90bf045a174c20480152532468c2da859d0b3209bc12d833d2546440430882ab0b2619a489c830d07020a4c04e8fa7254f042c06752a58b6a1062951c5970b3a017c8c185d300ba42fc3d5876d0f6e0134116826f04b20b0c15052a186461c043485299a532468294fc26505a616742cd8043006249cc0c2810f011d4a76151916d071e44e2947c59d0b2a09bc947529ba34211e42499189015a3e9a94cc5cd22f64a5e242918ea52b1dcc4418690a527172c8cf822b0b6a16742cd85990b2a37c46f99237049209ec137830f0646012c08e8f13217e0c2c184916d00ba0d4413283910062039c10281c9030a051a948c6c502c60d5a947d0bf059a0992946c2ab056e44040558fa6a51700f411782a90b8e0912944c18502fe0812943c6c502c6140a942c6c70d9a1d3a941c049083d4a063768528a4ff02ac0654099846a3b2a04bc099002a025a93ec5670b0549be209926ea4f7178c1a6806504cd49e693c8187028d49e693982050302051a937c61d016e11a2003c007000a49ba93bc0ab059a0a8293ac147004e49cc08680caa4e7046c08c8204a4cf17dc813d2670f6d12ae32484aaa0430abc813471fa0420abc82b471d8e3a1ccc38f527180ce00c2921c2370662490a937c66905e949b62b684aa8f7b1dec3de4819908e2062409c76d102549ae00380010baa096292ec007000a0c6492e52699026499e4468860903b21e440e52658c22183c8105263911a1f02930c7e506e520b63b9882ca4bf1dbc431525d870619a417b48158ede20523dcc88f0f71496e01b80351ed11f0e3dc888f0f851f6e44687b68f8b1f6c44487c4a4b317542fb525782024956427878f90f21e3a929c15d02c200c2928c15f02b600c20a9c15502a600c2927c6ed033a14a224bc6290182125a926c06904cd492e3f5889d112149261f78402a48f0cac08e8308a48b02f407b5243823a19d41845241833206742355177a482462c2499176a483120423d917ea47f08cc01285a304d148f60f681f503ad48de1158244a2eb48f491f9174862348dc9208311063a40d2920d1410626416291fd23f20c60c4c8a2523da47a0c7c188831d207548fe18a8321206145d68ba923da47a0c64191902ea47b414418b913ea2eb40f489a831b22e948ee65684bf149148e625e84b3193548de89b9045062e45aa91ac06100ca0812919c21b0801) (ReplayFast.packedGroup 6 0x10921f9c40908550d161f9834484b708b412d4257845a095a12cc22d04b10956116825485970fd416542478456091a121c22b04850a36117828c849308ac12442f784620bda179c23105e5201e1f7923288030fbc20043ff87de0ffa1fec3ef07f9132620684c8884f10242134429881210a2263c40d098d145e2b08516893b159424e47a5900e1e92402c80710091f5e40387d68f27201c3c941e790a6079a3d0c8530f41209642988248ff3214c421479190a61e423ccc8530f31004e3fc80128f6b1fe43da47858ff21e123bac8470ee920e642388388f13211c3c4487790f221da411c87910451f4e43c87d28f9b21e43e647dd91161f72418c88b106121c644a8892907f225441f47ed912a1fb23e5c8950f95216e44e885a8ef322743bc483d913a20f240fc89d103d1fae44e87ea8fbf22743ef485f90e2220a41bc871106d1fde43887f68fcf21c43f348459112211241ac88f1069215e44688568ed722343b54827911a209a398c8a10e61217644f873090b7226c398459390b6164a42cc8590b25215e42b85928f53217c2c947a790ba164a0f3c7a703cd1e963d481e68ef31e940f340138ef2004a3bac77500251dc63b880128ed71dac0094245845616fc122438b87e20e2a1c6c3f1071914562b0851489eb158c27a44f78ac613da24fc565093d15d62af85748ae7157c2b9535b84364d6a9a9c3f726a54a062b492808b07159c2c1533d8ace4cf299bc73f266d4cd61199334a62715ac9895343846a4d0a998c3f726614bae2f692eaa607086498152b98eba4ae2987c613261d4b9620992e4a5cf104c97352ed8cfe4bb2964c41325914a8e2e092a2a6c7088495652b387e24aca96dc41325b54a4e2049292a54b103c9525283881e4a0a963c569258d493e2a8924e85b30fec16c44af8ada12ba14ec23505390a8611a82a0853f08d414f441f881e107a292c5690a4911b6209846c88cf104c233446588261192923c237248d12a62b684a8894f15b425344ad8ada12b21aac3f906a90d661fc835886b70fe41ad43ab87ee0eaa1d2c3f707490e8e1fb83a284cf08cc13342638466098a134c23304d10a8e11a82a2860b08dc1824309846e0c2226cc41509b1098611982608883104422045078ad6141a282c56b0a09140e2b5850286a70fe41a9435787f20d5a186c23706190c1e11b8306861708dc18542a5846a0a92221c411088510fe208843e8877104421d443d882210f2234c41308d111ae209846a89ff15ac27f45018ad61402296c5690a5914a62b485288a4f15a4293452b8ad214aa920c413248115f62b3857c8af7159c2bd45818ace16029aec41126c54cfe1bd935ca64308d499045b18b624cfa943c56b250d4a6e11b929aa5230fe4948527b846649ea9b9c0432672051a9b8c17726df21343cbc88b0f2d4db62b8904484cb17b413247bf91161efa3f0c88b0fc14dae347936988324d9e4078884a6cb01849b092dca6c701a42f68442a6c303ac07380308833101c20c535f8b46009496e535d87f21aec0ab8356a6b7157c3ae85748aff154c2bf532fa6a2198a625cc4b265e29ac1b38b5ea65f0dc49974c4b954e312c1b48b6ea6b308341d9818f03654d5e0d280df04094d56107885503661e8e40387a2a68b086c9a253538dde0e922bcc55f0af14d4631d86390b654d3e1fc815706a54d3602e8043011d4d2e16a865f05bd4d2639a873d0e294d1e3b092af266616ca9a2c55f0eba15d495e9248a687104c30e85b2a683011c93f533f8b46009413343a787ee0e9a99ec2250afd4cee00e8025011d4ce6010808ea66f1cdc38d533580ba099a999c5eb0bce1d3a17ac23105e94cc637783a6a55f1d84957532f95420d94553532d90ce1e0e4238782a657088c0c553298466178c131532781b20b2a1d4c3f707514c961fb86ef07514c8e0cd81d6a643187405b82a2a63f16ec2fb531d845e0274146531b8c8e190c2d9450d89e6143298bc22f013a0a4a2c1c7690b053f767ee93171f8e11e47fb53179fba4c5c23b8fcaa63316ec20c531788fa3f767f08fdd091e3efa98ac73d0e661b72989c1590a054c4623f847b23e94c3e11780a50525203e423880ea61b07a40f9818aa617198432f874ea49b17b492653098c6a0fd406c82c8a60f1d4c37186230a6e1c2c32c8893112a21d2201c75507de086c1e58402a60b1d5c20053038abe1d6426185768a2316fc01b8510a6031704308822f013a4a8c14892ffa4c61eaa97ec0d50ebe1d3a97dc4110ada15ac22152f98d961b4c3a752f785b202c40778468a5eb029414847d9911a1f62979c6270c46300a978c22325df039408850bba17609dc1389004a17742ec136903ea5db04a426c434387e60d0a3bbc77710154ae61f792b884cb08cc03482d504c94bae1a3924ca5d3479c2498fe4a5cf02b423352e5833a066423352e38ad6494c018819704094b863fd87cf913a1f3a96fc1ef040204420d8c55f0aee06c43cec84b0dd322543ce40d58dd61ba42d940d181a2005c06a52dd8466099296dc0ad08d14936119924ca5b34b5c8f692cd23b14b5e96b847b08f23faa96bd20b09263f5a96ac61908d2119401486f10b654b4e136908a9e733cb47a384791e714b460f080fca59f064428b52cd890211e47e052cb8c6a196a255c56d01de12aa964c0ad08d54b1e37884d30a51)) (q (ReplayFast.packedGroup 6 0x12e465654258cfa5092a72c6e50e15538e05f820b036953863b4938ca9bf07cc296542981ba50a2a49c21901b6524c2bc54dd806e09dc2e2832129b701ec3bf8246a4e308140919270a9b3069c37c8528a9af1d7c35086d8a9ab1d9c36c54d381be038401854d18332065ca67c087010200c2a66d3a70809532e0c786e5071553263aa85330855531e298845b0962481aa62c76724f950e610c84b92871530e3598151068950261ea8287281153062e38418a97f494401882fb06ad4ad60558235256952eea5d92f3180152f625b8b10a9774bcc3148ccea973189438753f9842a4fe298cc6e3263152de10a817aa79b08549e651df829605345e241279fba22748ef84932425048e09381230409483e9078ff308f647ca591c53d0a7e14c459154b5899a13fa9b7d36f02e931be37286e318dd52ce10983c70eae0db420054b187ee066c10254af83360ea2a2fc2a10c82517aa56c64901de12b29b3d3670d11520e0a89482a7bf0ec414393dea73f086c14383b10dce06549cf838d0fda1ff29d0d3a1057d0b2631a83b1050e0afc3e487cd0f9e200416481dd275552ae97082c8a64b0f7c99254a984364e7aa53c28707620afc3e487cd0f9e200416487232491529625884bf1481528e0cd9330a5a3082c3c887a125a1528692a80fca5eb1d6410c92f4a93f04b409d8030a93b0104065549b899a140aa4cc05304b5525e30d82a2a92b1b8c3855477a8ee06caa49c49d2923208c427548f829a079aa46c2eb0715522e08e8304a913058c28253198eaa4c62a43c4cd0e7a14a2a42c4150826149aa41c6b306855206424842aa8ff00840a3547d8e661cdca3dc52b28f307d493654778f421fcaa3ac1f50a5551ce2669286a8e31dd43e3546f8e521c2aa35d25f101548f691e81d728d60442a36c0830061501e1109406a8d7010c0419436a84f0fdca13546980864c0401854678312010c980808ea8cb4c442ba54639e464334136905ca8c31e5c3ff8404a8bf1874936545d8bd21102a2dc2270b0551660c881b2a8af1da42bd54559e4e514e868826d20c151469268454a89f13b438e544d844e5052a25c62923815126113857ca82318cc06d94110939511e155910aa88b408c15a912aa8873d1476c826f1dd5510613b9086a87f20fc42552ad84421da4956543da49206d4a1dc7a1100550e606d80fca7ef4fdc20c52f58c66036c97a52e381924b8aa1bc197033200c2a1ac20506a20b62a19c83f10414c960cd9324a863108424f542f8e6a1cf438d542d8eae0f2c9fe542b88b650a631b849ca84f1bcc1d394258cf21d3aa11c637059150862fb941fa4be1eb2a0ec80310a215e2a0dc6f70751506637685490e35505e3d58248a82b1d8c2bf5413831e0ecc0da53cb879a4f2aa08d37b01f9503e06c80fca81b1d1416c540b8a821d5421552cb909e21dc3c788490f9e036431a92cb112609d407f5409831e1b941c654078ed21602a02c75728074924a00c70b27ff21c43fe53fd842e03049f153fb826a04ac01853878ec64e1a9cec21b27394e269c48658a7f315e49b7817aa7ef1ed440853f5a4aa15e29f9c7cf0f154fc6373845b0a2d4fbe9288358a7db1be429653eb84960d129f4c4cd0a594f9e0ab8356a7cb011c06653e3a4924e9c07e53e1a71e19623d1c7a311313e3e15b8f8ea7bf0654373838ca7bb3e4415b912ea6d74dac07e53db8d361c529ecc15706b14f5e2f193d580ba4b7298cd31908554b4696881b4a7a707641c6538b8ed24e2a9e8c63f0cc54f3e2f192dca79b05340bd53cb8eae49229e4c19d0a554f1e319849ca78b17b422053c3844215f29e0c1f502214efe0c8853b277b1b8c28b53bb84f63d1a9dcc52f0af94ede11085550af94ed63fc8896a767023497853b18842113a9d7c42d0951197621684ad0e8a141232bc65d0e46195a9d6c20d27571d6c92453a9844e49f29d3c79110054e9610d875d24921ff43e582bb057a1254246939ca70f155c9c353a3a4920b049d0c7cd10014e7e3ae9248a73b1d749cc9248a737011c0695399a57a10aa9cbc0db09394e563c780fea72721dc32d5391815a034a9c7c80510f94e361138580a717089c2bf5389a6fa15e29c3c2210b014e163cc8802a7074c0404953818c66196a9bfc42b26fb214443d537b903e1e2a9bcc63705954dde2f19334a6eb03fc3c9c7930cb54dae3c7879ea6cb20b4406477190be1dc29abc6e30a294d1e32682e6a64f07ec0c553198e164c46438884aa60b089493e530180b2016c10252f7828204c401852578986495c98152f581fa19643c9c79310f94b5631e84aca59f010406592cd803e023a961c5c326d5164e42f8592a58318f433152bf885a141295dc0db01fd4abe3f5838aa55304a433f830aa54308cc9a35275808e49d294fc047255106c610781b0a533104c97b528d806e4a3293bc23326c949762e292a0a48b0fbc95f5233a5864b02450c20b248915fe2b3857e913f15a49ab489d89024c4244dc0392631225637592ae91270fd4993488f87de4c12446c2b72601184e30992f49117158496748898b8a4972441c22b253121e63ae92ba90a711cc966410980820422423c41325a9210e3af929e8aef08d493b42f184620bc2120c22b048110161f7840485930fd4164428f845e0a3a149c22f05250a4611782908857157c2bb44258812) (q (ReplayFast.packedGroup 6 0x38ca97dc05f25f556de0ea8716ab6b13b4ad9c7390e8e1b52ad8c56b0ada017c223843cab5f03cc16e4ea18ad615a42b6846708ca009c2d384d89a7715a42b68ea125ce34ea750ceab092a124c75084e91c6556b62b4856d016e187423655ab8cea0c2a55dc4bd157556a642f8688ab4f21c438355a5a7fe1c1aad1c56b0ad2562aad0c38f07c5508e06e9422ab3f083cacc842aa957037431b94aaab3b07440685393a7261012acdc75909864c0caccd37d0cb5565e3ad83fea7274e4c400559584361d743718533078e53a4ac9d3ff0e11564608f84d8ab1f0d1c1bf558d8cce19a46958d0f2b17105497655899a3a4d74684558780be10f2ac2c7550e1d560e04682e6ab031be40d383a8a97b170c43f88850fb2203c0038418a8071d5c3719402a78b01a49e2533187ba4cc2585d4bd161555fe3b286dc8dbf1d8436f53c183d24f02abec227298955ee02b8258aaf3182c31e92f8aaef178c6935575859a4b72ab9c2a91e0555c62f0843eaadf0c2cab6c5a7054555ae3b295698daa559e3a28662aac7132400583f2aabb1bb429254ed87ba0a8aa38c6890c4617caa1ec61d08d535f62db954b1ad3507c91b4d4b8ba601542144d338c220ac498b4d27868e099a690c5d52931344e2e985f69a230d1c1844d0d816a02dc1d44d0b807e092267cc03b006e3ae217bc117062e0bdc6a5824898e3341c1fc826f04da0dfc0c486d119f11c4e6868c71062e344c3898d3309063482638c5c7007e341c2728d270cda045c6388d11067e09ac6b44c7198e235f468947b98f721eb2389c33907ee074c3894c718b8e00fc63882490f561f6427284eb1a4e34cc336811708ee0bdc1c18d0aa7ef171c01f93f69afb0cd41fb83f929d935c62e286691ad3091c17a8d4b8fb21eaa69ec20d28791c4e38983e698e30ad469e4c4f867e0dca607c00d05ed301e1da8bb096930a2c6ac8d032aba558c6b48d531a9e352c3a1873b07f22d2418c8d7d180e0eec17583af189e13ac38d4c079aa60c646be874307ee1cec0f781f709ca13ac2948d710b02301c09c8c710e36303a638c3f7078e0f4c57a4c0f98e231d429a8afe980f0fe41bf4b4987ee558c6a9828b1a963564681955d1ad2543c6a3838307f2303c68383fb180e09345a44d699a9651c46a783371afa170c1878d532ace045c6b495690286354c1c18d4f066e1d0c1fb873b03de137c6b887190b022bfc29f8c74aad31c0c26f8d70aacf0e0c33482f70fb221fc34887011aed55961e68bd4aac73564aae8d4f1a060fdc199950caac306ac1f1555daac255746b1556186ba557e39d87490db1557627584831ae1556e3de8810aab3163417a5471aa1e351a145c28b28e23562aabc1ab01a551c6aab8d76814b0294a388612aaaf12146b155558fb60962aa9c44908810a2e14585c70b8238d2aa7c01f019d54ce00c9511804e03326e3c41919cf4d9426442a580a654ea145d51b1a0e0fdc1fc924329de522c33285a7061e0cac1968dc71a2e388c71d8de91bfa0a94206826b1b560a9c12187ab0f661ec43d7878310be21b4aa78ce7006e0a2c6fe82a71c760fec171864d2a2238d2145cd0700a61f6c1fb83f901e601d4a99828b06ce2efcaa8c3b50d150a2e683822d07ee0fe45e08bcb04a7094c1458856aa67341c1fd825506ce2e9aa88c7010c2218aa6e3c3f907ee522c195830f1a0e0fec01f8dc7110e1ed4123826b2aa2544468842a587ee0fec1524dc787f200fc1fb948b061e341c6e3826b2a65371e1fc83f729160cac18794ef0cca0ba43478dc6aaa3341c135826d19c1553e1fd9510aa9b0adc91b54f18ba601542fa8079097610a2683c74d0e76341ca78554b8ba6552632785f4aa8f01e4aa2d32d0be9347e6d582ab1c6900161c180049a17342ca978d1e9bf3174c2fa4dc787f237e49218dc6aa8719cc2d95541839e034aa9fc09d013e36aca978e16aa7b0c84123553b807210643bb8078aa73045c3b554ef87ee0fe408e830c968f53bc5a3553780aa01eaa9ac03f2a674fdc12342a581560a92a98d3f7246d54be1fb83fb2a5b187405b82a4aa5700dc18d88829b23184442b4d079b22341aa94c015083d549e4168816a84316f4a108882a94b171418d82468eff1dfc91b4da18aca03740f347758eea1eca6ccd4a5193612d45234d9187f20fec9944d8d8c121b52683cd071b3236442448da09b0b007c0664d0789d236146c8848708de341c6c69525808e07449c85523a87606caa90c17300f5547e2e984248a331464964551d80be1102a89c1ab2a251f8e1e08bca8f331f8c3cc8176a9e30feca78551b87ee0fe4a8cc1290cfe0c32a8bc44b2a2b011420f55138dfa0fa294ad2950f611f16436862a800b000c00282930f8a0bda439c8730cb5544608582dcaa1f0fdc1fd9502aa1b073c1f1550b8766306aa84c3830c224c5aa83d26d088554165778aed076a2bcaa81c0ab053954062e9805507e54c7e2e9931ea9ff00fca6054fd8bc21102a7dc66d022e1322a7cc24929ef1a3ca7ac85f0f6153ce334868ea9e3198c16f54efa9de0d941b48a90a9df29941b38b4aa9db0dfc09c86a107cd53ae1fc83fb00ba0982a74c3c7111d0fc61f886e510b51f7e1da81510d660bac1af8343111e1f7c3fd54e78eb64f8e10b93e29483539c5208c9b0976291a520c4c3096e2902a73ca49193a) (ReplayFast.packedGroup 6 0x226e203889a8c2708bc30948078eba201a927c0e525a9367e2b4924e8b1f163c6cf563bac7658f44d983b3121958f61da83cd11ed58ee4cf89cd078223eab1cc237046a58de1f2963587da58ce0cd83aaac6301249c8562f813a1844148562d8b86106291ec21f247958ae07484a8a9131b14a4456298bba177c3a74c4f84d60c4c62755758bc655d2a8bc5cb2a2d4a0e2e59282ac4f153cb1354918a96501a24fc42b2922127ab13c4cd2c4b067429456238c2a11b2b10c5e5087d587e0318204ac3b087c0708204ac370de413156199dfe3afc7a3888d1db11c4e3898d16ac2f509418556158ada039410248dd842605da46dc8db11ba16cab09d613091e11e48dc5613a36211f48d5561185d60c92b06c6410b6549163ae9244ac0318943a98658abfb02d428e846aabdf02ac15155d58e6e1cfc38a55cd8ebe1b52ae5c6a90db556c610781b2a827086425c94c8a63f0834a094e2f90aa201495c4d819d4a123473b445389da15a42b685f11b0235d42298d311d3211e46e3d2e71cb5114e71785f109ca35d46c085bb0f0e114c6878d2b1a0a19b408b84f319cf00fc6e344539c5e17c427287871b02108422684530f0e163c20495b12b92572c6a68d6b263e13cc336811719cd572e2dd803f0832202440888270f0a572c6798cdf13a713cca7d44538b761e1c2c7840908a656c4ae489d310ce203c98f803f08314c7e44d8cda93a716ec6fb931f0be6274c3278cf104f6359a229c1670f0e163c21085f12bce114a717c5f10b1e490c1a387471c5d56c63a385f11c5f1ce436e4d9b896e2f8a6c0ce2b0f0e163c21085f11aea346c2728e2709e613ac7178d9b1b02114a6cdc5670ad632842b88e209b03579c39c87470be2062436e4d7d839e4d0267fc38f0539275615b8d7c93a735ec13d8cfe8b1f365c3c385f11b36163c6c4856b0ada35d468484e32b7636546c784f32b6232622c7cd9b0f0e37dc39c87470be216ecae68d751a123514115858f1b2a139436a458f881215ac27989d313aa10644048813104e163c1f98857009a0154333866d19ba369c6c083312bdd366e3c384210be2366c22655cd807e35126cdc7390e8e17c4ae695fd1b355736aea95cd1b1d57f627386d4abab17c4add8d751a1157362388d92ab8b0b341d455b18936364a976c4b317111e1e3c38e4f8ad615b4aea47878f0e57fc13d85bd0ad615a47279601082a4bb427284e32c06570c97d831b2a69393e2f88e4f2bfa570a727c40d1c9e13b497d4e4f8f0e57fc13d85bd1bee15ac2b6889b1016497cad8935d1c9e552472155b18f0e57fc13d85bd1bee3694aa48d92a5f715ac2b695cc8f0f56c472195b125f656243c38d5ca5f756c497d859f2b8a39042398e4eab6315b42b5935d1b2656c46c484851b49582e0e793e4ab9f0aac72752fbac16580cae792fb0e721d1c2f8960d1c2a13b436b47878be21e1ab06d2fb2c1a5624b07c4931c9d583697d85690ada4b9c720846f1c85582e97d8d8b00ba07fc3a382e92c160d5c133560ba5f6362c2f88d752bd65622ae7d2fb2b9d58261a383090042349ab01c56b0ada580ab03c0452b8d581613d8246ab9f362c02e8d269bef1d1c2f887391bee1b52ab1c6a107d937de27695cf0ba617542f88d752b12558c6fb56039ba24d746c056018ad615b46ca935d1c8957fe2b5856d19da4d7466e55638ad215b423c92e72ac557f634195b2aa5709eca9555898ad615b4ac455fb8fb61df2afcc26f04f63372afbc6890dfa575a9b4c691007e4da2afac0ab054157ce0e795d6abe3042c04755ef808e1d040ff81f90e8e0474ade924300620d6405581890752073c0a355ed8f0a206aa6dc05329b557ae0c495e782164d32ae2c5690ada02b423655bf859a0b72addc5690ada4b9a92bc21924ad364611785b71b21095e19f8256a62f02ac0694dc386da05dc9c28400999b33345944d759b861e1c98b84951ae94c5e27484931ab5188631085f29d431bfc3444dc38f0e35ea6dfc6670d1d1e1eadd8d3b1b7e370c6fb87871d423a2a6fbc56b0ada17542e995c48f0f15a42b6822b0b7a56b4af38787262e18342324787813a56b4af3803b0b7a15a42b687870f5648dcadf877304f209bc1878cff1bee36940218189269a03cc06281ab08ce57a60138146a62f10349318857262e19b433383811bc656f4757528d80a64a326e1c495091a124c73b84e91c4133366668535199d36feadd95ad1b8612542498dbf09d236b2af3c2b70552370aaf2c11d028d578e24d8eaaab7756ec27595b2abc31754029827504b1577e2748d5a8ee716f43b955dd8b7a48daaedc58d0d1d57660c4808eabaf0ccc1f655d59a8a4d746ae55d384361d7420292bd26b5558e2b5856d0baa174c6c7935d1c81163e2c7858b2ac557462dd827b0bed4fd625c80db04324fd407f55cf8ad615b42ea85d32b9b36249ae8e149c9315ac2b68d9726ba3922ae5c27b2a6d572602181892b8f017404a55c59b4a4d7472755c38ad615b46d3935d1ca156462b585692b21570608e830aab7756ecad955bf8b7a00ec12455bd8cea0474198830aab7713b4add8493113a386aaddce6908f638e2adcc3472485342e2e38d0aa673006499c55b58ace15ac65084b719453aae02b85db0851398e0e983ec9c67053410a85090eaa4dc42ba4d3b9a76398c75595b508f2)))) (q (q (ReplayFast.packedGroup 6 0x4eaa5e9c3c907662f4a9efc3c907662f428dcc1eb03f604428d8cc67194e4f7c60551aba362120c23891aaa36346e423791b0af0f1044207844eaf0b5d64109820d14bd5e0ebc183b5079a2beabc1cc7507662c9abc0c6e3032214ec28a576b8e7e067cbb583aa836706cc385577fa936156abb1c1a12ec53f760f981fb0172054a44ec54d0e29049e7ee8127113a125424891e2aefb116c7eb577b80ae096a1ddc3b907762c22bbcc4b519795dde10d8578ad771d74b5d40f981f210aabbac5490e295dce0f485808eff1dfc03d57058e8a5c14b065771823e13babb7c43100d54f6e39f873727b55db61759476ae535ca4559568d8e9a1d2c3a2835b040a5a34bb5c74d0e960484b575769960a31841e08c94aecf456c18b908ca28341648a0831b23855d962f28442aec7135429657618cea0c22bafc0e509515d762598b1690c700dc431575b89a2140abacc21b041e085452e57578bca10eabaac14d02963142b75d6f52dd55d4e1d783c5078e2bfab8ccaa904122c120dcc3c52e3250ec0dc4c8b991612f42598c88aea31aacaea574f8c2a11a247fc9b911fe0f144bb574d8152029c1024a21897e12c4510574b8092032aba4c12507220c12ba3c063087d5d1630b82a0ae870baca41574181660812917d22f0642425ab9fc1bb01a54cc617c933103e60d5ab9ec415081e13bab9dc015003e034ab9cc9c7096226f2b9bc1630cfe0d6ab9ac1f507555cce2aa94e08aaf155ca705731803e10fab97c617053d5cb6259845b24155cae02d8164ae5312dc55756fd8a9e5bf2b93c947128a16cab92d32516615c8e12694c2ae430ebc598571f8e6e1d146c6571d8bba182ab8dc023087d5c6610683c508015c5e258942a95b72b6c56b83b3175d5c463a6873f0e961d149a892a1046a08dcb884adb878a0ebc56d571586ae0d540af92dc909b21342ba57138e7e1d141819711ae220d6a267c4cf0a054a060f99280ae2307cc1d5570f808e051ab86c2f9074d5c2e119823706a95c2630b95f4a8ef532c1e0818f28ed5c1e01b87c10ee55c1621696e4ac1b1914b06570385fe0e9ab80cae9079a3012b7fc3d315b95bf62699624a5574684955917aadf70ccc38b56f9899e5bde28184ff02c210fab7ac415082213fa33fc237082a19fc2d948c7918a231c2d94951929e25442d956f38386034ab78c2fd06ad5bbe0ab837b26555bb639b87450d320de436c56eba4a61412b74c2e90d015b9e2679312adcb133c27f56e3899e4a1ab70c2250b054e6610d875d0a7a4e64a74c36b29d15b7e061931ead77086c1e296baa8674fc4a19942a8ae708540a585728f471b8c0c8870903671e8c0d956dd818605f2b6dc7e106855b661e68ae6adaf2fa42588be2a8cb14f410a9464adab1d74109853d273252cab69c55127914dc61c7829e8ae74dc42b956d185f24a42ac2c16306b55196a329584ad9f14fc05f8fe6ad9b1cdc3a286d4a6ab4d5421556cb896e28c2b64c21504222892b63c8712b095b160f48528ac2b087cb0a56c38a820f34b3356b1896e0854b5856c185f24cc2b5fc1f306b55aee29f96baad7b1d74b5dd399100d5ae63ac857882ef052c0bb56b78a9214aab5ac7e10689598e02a96631bf15ace9398164ad631d6432985788d5f106c35785cead5f04941025177a2ee3eb47ce84791f415ab601b877300aa1f02b55c03f00763f2ab54c16306b15a9e01f8246aaab55543d55255806e00ec76347c58f8a1eba07cd25501f155ee2ed957aad4b0494b464c39879a223a0edc83f0ff906de25b8b3c82fb06dc0ec81b882f305f40ed81788f3b1504a05879d037128f661c8a3d09723112b51ca2714425a8625b8a24ace711bcb39569f80ca099a5b1ca7116f20d9c5b1569d89e20592b3dc0a92cf55a6e954835aad3341b47b8847b20fd5a5eb2c906d090e3dc2645cc930962322ab4accad2d2714246515691834e0eaab3cc06925b9409e032967894af1754af090270be9294652884b114ad5a3e0d3819d07d55a361c8830aad17137427f5689802e007c04a568780ba016c1ad5685802a3612b41c7ff0fba0c9ab40c36d166559fe926844eacfb0054b3b567b8382032aa88c0472a211f0e3e18258acf30d34133566584365992b3bc0a90382034ab3ac7ff0fc2530ab39d2db20fd59c63118bbcacdf4dc42bc566d823a0c22b35c1d501a159a69398146accf4d6c95e8806accb1d74a0e8806acc74cb403c5511839e54440a35661967a298c2848b38acbf112402f9570acbb12e45f94653909e21dc3294bd5acba0f1c1d78bd4acbb2f2c1dd8be0acb7596c83384811ec5596e24984791ecd5966242848d1ec5595e83484931ed1595605580ceabf757ec03c5653967e18a45cf56518cd24b0ab27cb9f07962de2b26cb7b07aa2b22b25c7031ea559265a08ac5079a2ccab23c01f05410bde33682f6ac8b16e4347471385161c4a4eac03b13a93a862df8ea0ac8716eca9a55498b6e55226b8c31b1ae14c662999318a92712e4a4954b98ea652e297ac4bb25e94a661fd9298ac0b16f4b02564182165272aa6c03b2a991b7e1fb86de98e30cdc638554b8b6e552a6d0c3f51b4154261579508a8570374a1553f1832a4fc2b1fc217281d58be158962eac7b0f249d64773806e1dca690c2751a4133e601f8cf8a9970f04a6553cb841a4f2aa05c20f2815) (ReplayFast.packedGroup 6 0x341c6b6826f1d250b0611c82c0b0bf13ec033844080ff1ae4282407d80fe000403e585d87b652bac2dc7670af5616621d975730af17a43a75855826a04ac1fd9361040a06649fd443d84660b62031c0630879614e10b9248b06b18dca14983505955c6e2d2971ab0a32ecc5eb83c717d9613ec278c1d079630cac27c3c307a2320ac26c6332755612e4a289470061539e25d94e6980f0abc82f4baf975e301c5de584980be024ac23c3c70eae564ca5958458c321192c21c6a10ab21c72c20c73f0e66198ac1fc5ff0c0a0352b4dc16329124a1cb3c969ab07b1ab438e583b8d425732c1cc6030bfa0352c1bd423285260d641287d4a95752aca54445388a634eabc1c22529894f863ad93e107fd1dd63ba8240ab3f1d64acf4ac7876a2b1a5b2cac916f60f045b24b29876a2ca2bb4d7832ed1325e3ac8755192d133e35e84cead6f1bb4b5b56f18d7e5bc2b72c6bd2dc915fe112857eb06700e4b165605806e5812aa6c5c12a995bf637896fcada71bb4b6956e78d7a5b9ab54c6c52d5159e62f69678a9470f7ca515271882249c2abcc56d2af150d61fd9434af6f606c8c750f5a1ea5edac18d74f23c560be324863d05bd5666acc96b8a5b34b6413c827320194b6684a826b21e13e8624684731f41478e96c8853a3c61214429582da32642f41379044b05760ac7ced82d090a12347ce582d9f46124c8bc582ba32a45fc2438facb0530adc80c582788ca02e2c12d0eb04d64222bd1c0190042025288ed0750556447284dcf612f453e3e7c7909b1fd60aa484549518b66231c4a8850912953efe25e84b313cd214e429848d1f7d3e267c482b7056240727c4cf8905563d8ac10c7bf0ffd3d86c108f60b047185423257bda13e5ef47fc51e3b04611d424391e2b0473f2c2378fe0b0430ae415782b51eb53d86bfc8f6105563e1abfcc2b72ff1607e3278fb8b03b4344830826f239d606e5c284bd17055cdeb9b9286b033006c0118094b02f017cb105815a10a439c137921cb02717743255811885a5222c07d1c5219609bc82d580d82f64e141fe580b80ba5f9ac04c73f0e8a141cbfbc1f30a5106de0db8b3eafeb41a486b826f23d54f76bfb92ed897a4bb278bd3dd1e2d5beebfa97fca1eb1cfc39b83372df5426e7c7912a9ea33d4484d827b04da43d2bf9c2150cb1179e2f38262a6ff5fccbcb46598eb24dfc32c5795af2a5e5a329c7590ca610aac03c669007a4b0abfad01905623d7a6cdcbeb1b362fa27c7d7f505563e3abfacf690562408abe1ceb52f7e5fd4be1580597ae49145f4580385663e52c00c5bd00aa1f02bffd801209e5ffc7705801b0025ffc1358ef2b0033c6413690c4afff09dc1389012affb413c7d682a922095efe15b97beaff73d34776826f1db55fe615882b920355fd615893f69d6b5fd475a57bf84da5efa9eed3dd204a0ac47b552d3a1da4b4c7a357f7971612c45cd57f585620adc76541b7836e2cda78bd12f1fe60aa484b4c6198c243dc84f826d1ea931866308ee104de3bca630c27b1e2d2bee57d8c60afe74e3cbc757f184460442bf7cb6f166a0f2456553abaf2a4eaab94d72915695e569c79794afdb2f4c5ef57e19f6e416c154910c9ea33bbc76e826f1ea159467b7826d1f0157ee02995fa9d8b3acc1378ec4a7ef3dbc13a8f58a137426c13a900ea1874fdc6854cb58a1232d2826c8c1124a14244955011a0fa09d48044f17a02609d484f4ef180725942764d0111de23b7c76482731d9d3bc678b827904d63bc278bd7e11e2d4046826827d04e209dc808504da186400413a904ca18709ec13690c2afd73ce423784851e795fa62de85c10b8e47da871c46f21c55f9e2f392dcafcb422c83cc47920f15f8e2f382d525b95f861378ee6a84317541379420afbf00e496157dd8cce4b0abedd0c50556428abddc26d2f755f663348690afaf199c34857d5afaa3c94768826f1dd15f56bea905f04ea400abeac26d04f6433abdcc26d2f715f4e9228aa6afa316f494652a19e26412413690be8e971d3439f874b0e8a4d7c95057a587665e92be7d24519595f367a0908504da439abe4d7c52f915f2e5cd934516f15f16be597c51db15f2e138827720155f2685e904504da3c42be3c64125925d7aa21d7c128855f161358eea993b12c464e57c3af8609d413d8ffcaf8740a413690aeaf835f0413a827b20155f06844826d21d53ad675a82ab1d615efe1558f74af7b0aa489955739d8e55cc77057bb80a61f029eec2ab27b95ee602997b4af6f1cdc3a2978aaf6b17043e0c0370f82091abd9c15303155ec615391c6af5f015402990deaf5b17041234c6198c22c12bd5cef505563b3a87ed0fd055640fabc2c05500a6437257bcaf716022f5c1de8c5cae335e14b8c55998eb25662bd4c4bd18fd5e9e3e7942298c331841de8bdc95ef2bdc1e483b317992bde56f83b115ed5e960c78d3caeb33eb423a918aae335d64b8c4fb99f720adc82f57a39f7644441549060af431cdc9d44bd397a62ba41d88afcaf3f006c01480d2a47348e4656579d961e4c7c633579b8436084c4704c7998fe31e4640579989362742bcbc75b08095e563ad8658af274df432b541da83a4ae263cc4b718f14e263ac9388af23086c9efc75d0af24af4a544afba7be2bec1d88ae6af1f1d6c32a578d8d461b5abc5c6a30db15e263ad8655271e)) (q (ReplayFast.packedGroup 6 0x146c714801b083e13ba416c4d10d7a07ec936845f02ba21ac21c841119fa146471e8c591d0e62b4416880d254a33f471e855f1c6227642e18419006600c262cc86b0d7a13f42ae81fd0e9e056421b8411250e14642af8c871566314c3b28cad25fa1b4cbd48caf06ce3162643c55f13b11af643584370822134428c855f0a061cf435e8b1b24da31f622e89d90b652c6e0fa84a30a5921ae28084ff03f61d1425644d18abe158458d89f90aca32dc2b18cc113f6134428c8c7d10d65c14c3a850098fb2c6c2b0855f194d303610f92ee96372c5458d8a538ac615846628a53191a4edcc488c0c96371344526c6b90a0607aca624401a8021002397d86b0b6513462b0856309a229343978b1519891cbe26885630ac229346468cfd1c7a1cbc0ef8a530ed2330c9db8b1b079a31f437f978898fb158c526856109a2294c6468c0d8ac615849db8b1b079a1da4661872b03be188ca024a538ac61584646857b27524d8c2978a5316360f3460686e90ffa4f2a606c1e329c5293660684d118fa10b42b28561149a32ec58ac76330fd29362b28c0d09a231f42168561276e2c5464383cd1956089c52681e30e4a02fc2a18d3c995715942168561276e2c54643872b03be15f42c194150a5e32e465d86231a5131f6a6281eb00fd31663118df4981b13443b384d10af64ea49b1987f0a5e2c362b081e30e4a31f46558b0d148a0f3405f8d3c89a315842af8ca70abe15844fc8565196e158c66084150a3221aca4494ad18b230342689705094e12b40fd80b101da14140188269083a2e541268d87090a368a748c1fb0a0d398625384a90e7e51d2293c5250a4e1cfca3c4e5d834e4fb2716c7631c593936730846f1c6138b62a497732d6d38a637886f50b65389631e926c9c07171438183232fad3786c598e2c9b6729542608cc69af303942564d7380aa62b4a9384269abf158c2af8ca09a7f1d1425085069a73121c69f45df8bbe1af42d94d35859a59e267ece3d19fa12146af8d3509d2122469c4d358ac6157c7148e251a6a142a6afccfd090a122427184df1c59355607680309a733a4474298bb1a6b62acc564d29879a501267ece971c7a158c2af850b19fa20cc41398ad09c63a2267ece371c7a16e467e98af007e35e267ec4831d12137c751486b8aca15842b1855f198210b465b45198a32172c4358cfd0ed255a267ec51910d6172c43785650ac6157c659863d199f1d94331486f8eca61f2435cd391c7a146467e864f1a52172c2ca85650ac6157c435886f195a331cc388cbc90df01242b1886f08aa5b34abe94c50ece07b411086d5019a5a1435c80ad2a0d21be651876730f921ae71e85b50b2e146469c8d2919fa333c327848908e634d472e810b2cd6380c15a870106464a740558db30c2218ac437886b10be497c345858d0be5333e32780490abe042c24484731ae6357cb3580ad2592355406687010a9615446674d35815a4a72697c05f088e025267ecd791a5216642da8e97009262ec419883b106e204c3da88652a3e393467e803704f654aca9e85f71bc237d42ea9247068e368a67eccfd02163a7a694d5251a7e34bc41398ad1a52136c2448d349a5f158c2af88330a1634baa92c48d091613a47514e9f888e612269cc5190b963aa474f848d1a713a7e28c85cb1d52549424481d11d3d549628c80490b963aa406980ad08e6398228cc519317238dc24684731a32549470c553d84f254f2c5dc5630abe142ac5cc5191c5a62de2448e36b16b02b406758b3890a3a8ac58c1d127c9146671e84850b6a35e401f98af090614629b2d36508311466243846f0a3162be20c9365315914662cb8ea31a7e399c28c8e88b15b199c2b08563098d62ae4138832b153029c056926caa3f15942b1951e9d5b01142258092823f047c0184ea78ed24b0271ecea7315213a471e4ea79d4e122475658a9890a3ab2152c5c704da0a920c9d26301460a4c0c9876a85eb19b417a58a781024caac52c03500f1628e3ac842ab06b0374c1a58a1898612ec61b56bd84365af2b97d72f2a5a49b2c4fc6950d3e5832c4ec3f90d761d3aa1ec0b7287962560349894844b08942be589b87c21c72c4cc6030bfa16cac4bc01b0052033a91ad23504d162562f6843ea5ff4bfc12445058d821412a4bc397292d624ea128306a9f31714a7c58918a8614dc58d46778cf619dc3a7524b8bc6099a1c6d24b071919be338866f0e9d623e10583d5017a06d2c46c6ef0755622e10b83cb24916226098814126c14de64fa89f300e6527c55f4df381ba4de26f8cdf31be20812c43c6e90ffa0ff2c42c6b70d6a16cac41c7290e0d4dd610b80db0eb618cc25d9374b1030dec9ec587f8aa615eac3ec6b90da961ee3af86a10c125c7c33158798d7261de21692bf30eb07ec25658738c1255faa66c21700e6533407f5871885a11529c2d3852f2d61be300986eb0cf1d64c33586f8c0e0352c36c75f0e2961a621694acb0cf08642618578ab6f0394927871b00be619c208863d24da15b43b095b730d161ae014846ab0d3010c04a928929a216ac92055b78e861a8438a81d30e2d22561548dc08e37039431e926d043e0444adb856d0c7a22543b0871aab6f1cf43b086630d8e56dc38a58678c7a61963b098638c12198a44ac761112a1d3c37692c88e371d0c0e881cf0e35618634a95cc9d27) (q (ReplayFast.packedGroup 6 0x27cc4fa84a503c6077c39b87330366139c26e84a308ba16cc650843703be1cdc2b1855f085e12b422680e50bfe36ca28cc1b30b9a13ac26b44d38abe10dcbb48563163a2c5c66444a583be12942b085630abe1d9c66044a5886e077c39b85610abe61e465344378ece077a0f1c1df0ece12940d9867303be1cdc39a85610ac6157c660843703c512960d9867303be1ccc25294d90a5258940f481f30afa06cc34d869d0ac6157c2678cc9163a30f42a183d307ce3832252c4eb0365128e2538b1b24d9078e74884ac83bf06cc27581df0af615842af81e3086e077c0d9872510d510de2168ca683c7077c0f184cd0a4d078e0ef857b03c607d42529487086d078e22e81df0366134c0f1873d0e7e19c4256842d0946006c2ce841f0a31128e20981b30b66173428c41e383be078c21684ad099a60220f1c55d0366077c0f184d308ba104c25185b30b9a135a251c01b0b3a107c26b41e38ce614a40f981f71a7e19ba0efc57b036615842b1855f198227d44f981df03c6332434d86ed0d565834a3d845d0b662c342af85630af627d44f981b303c63324355869b0ac233040ef86ed2c1a51ec22e85b30aba07d410084a30a5258a46af84a189c211320f1c57b0ac6157c0ef8561198206cc0f1852709c2118a0f1c57b0abe158c0ef81e314aa331c31184d113e627d42b08cc10366157422e84a109ae33542e6866f0b6529562af8563198e130452a80e50c46158466081b3095a1cfc26b8ea309c2150cb128b1c89a3157c2b186450982328452a842f1af1078e0ef857b0abe158c2b08cc10366078c2688b1c961b2c3425644d193ea27cc31e84d12dfa067452985fd2581294e71485b308ba14aa0f1c1df0af6157c2b181e314a62c5ea8985431c192c362178ca094a7157c2b181b30af6158466081df0e575364392c4e109ad077e2bd855f0ac61584660854d0a9e332458e81df03c70f545fc41df836615ec2af85630ac233042a6854f163a3324273852f0d061cac0f181df0e4a1c2444b87a1162e06d22bdc57b161a151c58a8a52961b3154079857b0a5e49f49b181eb03da19742a38b15161931562bd81b30ac213742a3886b275210b45224b17891a121c71b4abf834e1be41d3482d9132201492441b986da06e235ec5e12a39141e35c92be89a317243314437840207ec2ae874f0a0e104421b84a3085a157c4ec84d11c51141e283851f094d135e26b8de08a4328942608b9a8a33157426b85190e9e146c6f0451999a6121466a44d7890662da269c645086e12b2268c1b30b9a118e2318e6708de38da231c473090a386221ac7370e6a61da212c5a10b4a10dc41641b383661d9c0d984d10a8e15ea0d9c425086a1af426885190ac6157c23184d3082210b4218842f13e638a42778b1b0a5e15342a78cc9163a135c22e845f094216cc0d998850d0106ce2af856313e6527c55f872b0aba078c0ef872505d20474a3b803118da010c0a2804707ee0c0c22b8c3d18ae0f4c1b181b325f23e7226bc5630abe27cc0ef8e5d24da31b43a2960d2dd251da269c463086a1344269845f2c55134e26885190d7a10d4212844f0abe158c43589f513e6135c378804309a612b496a8745198e1a04260811d28da2952269c0430ac6157c4f989f509a5135e021960d094e12b422f84d381ca03b4a4f808e88c7109421a86bd09a214642ae85630abe1054231844f099a27cc26a84d32c1a129c256845f0a4207b4100946888c7105421284350d7a134467e85190ac6157c2168431085e27cc269960d0b66117493680e501d2118c7268449171e4de4677846f19d1109621a86bd09a214642b1855f081e109426b842d086227cc26a84d3083a00c4b06845f01d249b226bc40f0ac6157c26689f309aa134c20e84db2c1a3984256845f1aa9109621a86bd09a233f428c8e3d0aca158c21284d7088a2c5c67a8e831ae6391a58bce3d162e20a4c5684e91d0a12247444b178ac6157c41a850a89af103c2b1855f08aa10b4218842f13e638a4274804b0a4e14a422f81a0884b15942b18447089652b47258e87315a20a440a8425252617449ea8d9c88c7158c2af88b714aa10b426b882c886b1af426885190aca158c2af8cb313ce27a42318435099a107462c84331c5213a4292443588c615942af89e913ce158c65986bd09a21464266841d18b210d42198e2909d214a405a81a1834200c2231cc870ac6157c2b28cb30d7a134428c8457089e178421a855f0aca279c4f48e290ac632cc0ef9473099a13bcb138c550a5e153458b8cbf08c63974296976318d606940189477028a0bac61b44638aca157c2a68cbf13ce27a471485631966589c58b852f28e6315426681df24de147423184690b4e32ac00c8145186e0c241d5976d18d532ae2b2855f13d2279c2b18cb324a6323635c850288c7157c2b289e713d238a42b18cb32c4e2c5c26681df002e009c23185b30bbe5b9c340814705d20bfca3b8c6a990f15942af89e913ce158c65986bd09a233f428c8c87008631642248e31090a3aa2643c5650abe27a44f385631966111c0228c59899a5b94a5a85010e7a1b040f992530b66118c29646bd8aca157c64d84d10d7a13346af482dac1a129c256845d03f614142d946bd8ac6157c65084d110d61af43a2873f0942537c28146bd90d610dc20884d10a321af40fd926d105a) (ReplayFast.packedGroup 6 0x309424f8759042a15e4427887719aa2d2c28a85070be252b49c08c1e8a0f0b6c613808d15221284abe8c25093e33542838b4a8a2b1124283d21d04f2421224fc2150eb21aec2848c2102c6140ca4494730a0e131421084491846307cc1d84b70c6630a4a6485330dc6212424f883d03c2145266ac2db184e55f461284a104be0234548806d19aa409c25e82150eb215e49fc884903ca053440f8c210a0e307ca4486332861335616d8c272afa309425e918e894302345488b4b00da0b6c6138c11266a49349bb837f06d2052c2f586472afa30943ac84a127f212dc6bc8c1e894355f4612808d1522142436d8c21094213fa669c1e330f9331e0ab969e997f2cd4517807314fd32ee3629584997310b46bc4bbf82e654da5d2c05317491dd63ba935c974b09c4a904859892612345d291468a37186428d846a9053180cc424815816e187415046218a366112008c4f30ba6102433388290022002c1f988171026205442f886110b218843444ba5891a1254274915490db199ca7c48298cce174c2df84f3099220a4413925f10fe51c2416c6bb31011ebe9d380fa8f1312f4acf471987664eb21e0c18f078206d2315c29d01d25cba100c27b2d59031638c8e09018a34b40e78ba4818b0fec6638dbb013a35b401d8e95056e32ec10087b30f12031407983f7105a1c647048bbf0b821ebc43682e30c9a32fc31542019ada3a5468381fd040207bc0fb8cb92a9a3a6c1358e930da237c2663ce9507ee0feca9684811cb132ee38c8e09105a0fdcab04bbf87ee0fec308860f1b7654b472c4ba5905a0fdc38c83e31c110eeea82975307762bd238cccbb04a213a41fb882d07f2522c6ed8ba51d360c641d687430e7607bc0fb8e8f0e321c0c60d8c2907060ecc6dd8af32a1e075a5d2ccbb09da0942416cd0703fa08040f781f7061e20b46ed951b1d022e947478cc71c120cac1988d6d1be23a6c1358e030b8a221c3da8cd304852e9665d84e904a120b66b683f707f620b46dd952d2a1e3a5472c84811a5920b66638e0919a6341c1fb83f907f60e0c5d2882d177d334e15a8e94998f0ce4199955e997732ec74a4cc5aa120c5c93187ab254532fe37e83e499730fdc1fc8cb9254532ee2428e6e99730c3c18d948b1bb532de17591349047509418646e789764eaa28bc0c31a79077622d86e7032a4fc428b884103ba208c24e411f85a64b72080c043023d03ee07d81dd020132ae55d8ac109662ae255dc4b11575321e3ab81910a7634f263ec0db29cd145e215943f0a2d31c6379970298db098c130859f2c8d31ae26197932605315e14e80af2e81315635d86dc9747167c2d3830b2e29295652a8ffb1f9a12147f6417982f22e86109946096b746acb0991c09637122c2448fca85eb045c17a4b178b7a090a586c1171ae1295652a8487092648b252ad1f9091a47ba508ca11090e124c9144a11a3ee12348f547138e26340a4f9d6b3040927a67b882a71f291a6e242869a9277121c249908a90d74ba424684851f891f0e23a9214887b08d421e4775a50e4932395d4892cf25aa2392c3fb0ed218fc3a746ab87f2056cb5782ef8d760d5a129cf89223241b41548fca84a33564395803b2a7e1aac12987251a0e0fdc1fc948b1b9a1f0c1288bad06360c4c71d8de918e22cba128c22d05de0bac126825112761dd23e1c3f907f62e841758ba28e571aac129872507ee345c145950f1b9a36ac1c1950d1bf91aae6ac872b1a2e543c68f42538d560fe43e182531b9a1c946ac8d07070637f41998de904d62cba3e1c2531b9a341c19f8de90f860ccc6fe47c38e4a0e0c355cdab0d5638d2129c30f0e4a3564683822d07ee0fe41fd95190516388c01d840d06560cb4a7783311bd237f433285a71c7609ac14f85c5048236ac3d587b110be1f0caa88253174d1f0e18783f92aa22f02392c7c31a0e0fdc1fd8725174a20b61268b308e4b341c1fb87250e5637f468b828b039e37341f1833f066637a2395c72b1ab11f0e1fc83f7177e1c946fe8d591a0e1f0c1998de904d62d6a3e1c3f907ee2efc3928dfd1ab20f8c0e78d170e570adc71a47259ab20ad471a46ab87ee4c84a878e170902345a34ec3f707f20cac182469b882e48cc24384831fed19ce1098217142119c6117809d0ed5162e25e8bf08acb159473b95bb1cbe11cc752457d89862e222bdc1111b3115966c08d368a4f13cca804519897a628a26bc7570c4a620c9f044d3813a134c2c385850f860a42269d237094a1eac2c59263052113462de827b0ee6507c68944a5aaaa48da251d867257a5e5a231c6b909fd078e35286970b65077e285850f029a13da0d9c5e1087506960d981a509ce128a0d2c1e303be118c97381a4884b152c9e141e383c6151c26b41e38a32077c2b285610abe32dc4f489e70ac632cc25281e3086638a40d986b9099a526c0f984eb0a5106962128d391c6d06860d281a0894b077c2b2855f0ac632cc35c85650abe158c6598561296a32da212c48d0849128e0d984ed09ad10de4168706884b121468c41e383be15942af8c9a83bf14640ef873509a25bd42528425086a10dc0f187370e66157c2668c7d094513462b1855f086e14644f989f5094a078c0ef852728fa11742d984d1198e1d840ef8527094a1ccc0d984d30e4a5892269c1b30a4e129439584d28a4f14642b184370abe))))) (q (q (q (ReplayFast.packedGroup 6 0x24840178025005616a400e849706fa236403988b105b6612c4b082a1049a42b480682ab21e5235e46b892111fb43c4136909491af24843dbc27b04ea40322a9d78712421edcbfd44afaf0e248425785530f6e3d3413c8eda8f6f104c79d84111e6a5e1c2cd85a30c1638ecbcc8f408aa70c9c1bc8f12895f0c9c1bc8497af0e125c4908411082646248c192a126be12bc3db89d0892f24842cd85a30822104c13b827d20f641c484a860b210a38ecbcc4327af0e25dc2d6802f0826105446b907b211e0c9c4c78309206e0bac4d185132126125c47e905b0442574c2a948fda06e0c642759098892f0d7c19f8497247e4032193d78711ae23f44bb832704420dac4904327882a103c193868309de088429788ff2ba6416c2a9c9db03a6154c1f64327882a423c209907b12ee0c9c11083af11fe144c4d148ff92ee0f1cae988ff13c24e1c4ed4327a09225dc110832712421f744a187ff116252a4acb89db28b6277a4a1c07306f6236247ecedb11af5e1c4bb89210472251a457c32119dd210618d92c290431cf439986d8903f1d7cbc5481d8bb65dea3c5c73d0e2d1966298943285c71564a63422185c60884283c41108265d7a110c221139e141c4e1854d1039141e32c9739137a271c11089cf092e2574298845b285650cc410881f134220fc424850711fa4c9414298368a0f222c39085068cb308844e7944d05c7125c17188410cb2271c45788d70432125c4ae8413082a250c060940f1c6a1e2c143881f134250ac72546598cb208842a989ce8cb322bc11089cf103a270c71d8659137a271c25a8e2c9373086407e48d7898612e44e588419c7626f2110c2210c52250a32cc4131c76531c4de42218442272c20784111372152e304844c894f0864a50842a844308844e386590a5e129c2a5849712ba18d442097f311ad2106730813911f9196611089c71cc223f471b89c30a66129c912854b8822104c25b8840894f125c4ae8635115e086426186588443398447e85551cc223f42a589c30a6e088420884130b02501c39b89cb094e188c90189bd244a126c9094e61835621d271dc411082638ea420d75f137915262a48841121d125e24b88758056103c00e841301a6478a24bc49705b6250c73089cf139612bc4de8413082a21d472e89c30c4a104cb9648759286273c4e587530c6626841df84b32c024c1c43a89c310e238dc2978e169cc3125c20996d31386250c25789bd05b6272c313972c9347104c20a89a31cba275a72fd3f704f6594270bc62529c925d623c920690832104502491d805e103c00e841509de1aa40a348418a6a27fa40ec413082a55722a4c5490a7615044fd4549921614cc4834497895e26f424b89a1082a104c72e89c308b622bc25a89750a923f5a24bc91d138e22bc25789bd096a125c71689ce8a9300ac00e80ce892f125c48e89c7115e12bc4de84b50a9200ac00e940711fa033405f85431fcd125e48e89c7115e154c4e784970416155447e44978a5e12bc4de84b501b6125c47e80bf26d6385a24bc52f095e26f425a854b1386116c9f88841103a125c4a14e17817e0f0248ec91d1386398470b87550a9a273a70bc8af095e26f425a8e610a5e086470b8e5f0855385e45789758182250a48ec4af137a116c457802b0b52103c00e84131286033c48e80c11c2e3f8411c82b5055618a44ba8fb31f1a53b44e74e61895e26f445784b50056007420994c7138638dc47e80cd2d9d397e427878f2871077629881dc9c5b22bc015801d08264e1c71688fd019a270c05f977c8a97152c71b4e598d725bd2723c87b0f2203ea2a4c5492f0e26e22bfc7630afd15264e588af095e26f425d80db00da4cec72389cf0a92270c72c89c7270e23f4105845b01fe4dec9e34e59843203fc3c7884f260614bc726c6a12e79152620984152da61bb447e85250a5e15244e380bf24ad391e4e584af1c8e26f2257c649095d391e0368e472f06271a725ce5d1385391e06d84bb043203fc3c7884f2606504ca05852f138638dc47e44af8822104c07784ae9c7b38f4810909c9c7b0a9c15a91309c7718f42534e37833a521271ad43927e6508a718c2f905dd388e304886e9c3312f431186589c2f596cb4c43bb879a0eea706c3bb2ea6542a704d6592cad380e8cb908d063a470a6fec3792da137d625b8b7c9be3083c29a93549bd30ed4a7245e98bd21ae4a8e4de18c7a605a5aec36d06c62d7261cc54118720f34b6387fc9bb710442199543191935562e38d549b9b1b14b9b4c778d76535a594c75f0db91dd62558774949f12f426084b3149d2bf65948afd079a31da594c3b3165136ee0e893c29b6728d4b2e8c009b57121423990669b472e2c25c8b9a9b3b119c8f14d879976360609492869ae705746464d6d8d725d6a6afc7450e6e1b72230c0e908c1356634a869f0b65355601f95309a7f0874c2a4d3987f6039c05a82049a6f073cb874d2d94223fe45088d2d1fd1347e2428d1e9a5b28442428fc89a53110c2cf846c9a3f11cc8f04d198d760d6a68bc41108665b8c2d94d03896a2e2267ec0e501be11a267acf5f090e4112607c383181e0a4a230c46124d933be2e3953499d355f4bc1808e99ab18f4bb2483d8d721b7228ac0e51c49141e10785350855128682c82771e3d127e16d8c272afa309425e82db184e023454884a12afa) (ReplayFast.packedGroup 6 0x43148d3899384de413a4c7d78f271e565a4c3c237046a58ca4c2c951301d25fe10983710b5925de1d6896512da250447d83bd133d25b64b688ed076624fa4b6c3b1079223da4b5c235005d240e11b823503d207b448183aa92d325044e683bf133d259e4a989c9076226c24b2c237046a0e8c1d281f512071cfc21e48b98e3608cc11a89031171258e119895f9cbe3b1475849379eee3d7c1368eb6917324dc45488b892b709acbfe48b9b12e08d49db8b151172255c4ad8f8f1fd6229c05f88ec92b712cc26088b2917322e44f589c912a6281c06d84b5285925664ab89530c52281a4abc6270c46255249bc0e32f4210f2481c63f05b207b42c148c986e25332454c0ef0c9210f238dc2df0e3622a44ab471b91521c6c481895b2f3e625c0ea94e112d24e7438d979f03aa625ca708969005216ac29e853112da259cadb84692da522a600e871b120624dc4ad85af0b3a16ac2d288a92f3e625c0ea940712d2086c25889630a2a56dc397896d0e1218a429e892f12b122a6454896928b60b72454c937046a12fc25888a912be258c92793b3085a23244b285091e2d255e49b8913846a3e3a38dc2dd12ae240c4899061046a24dc84d85ab02164164313862908e625ac4b690570e364b6a4abc903046a24dc4a3d79f2135244e16e8233120624dc4a382ab21a208d484d810b12263c9a4a3c235120624dc84d82dd120608d411990a502163bdc489c26d1225240e49b895b07620f2c1e1895912da240c4ab49358c124b02497c6e52809247629f939c921f1d4c312870692171d4c70b4907a1a6418c1368f288e13069c3844903846e08d41ee935291f3089c9dc48f58c860b6209ac01d044604d49fd94d3018e0442387c5490db61aec1bf470d8e1e1c8438648f1803a60e498548e98d421564c4d430186020eaa179c25b0b1a0bca472c5c72f75238e33494bd0d1d236e00e86a10e7a61bcae648cf874e0e8c30d95f49187086c25b86330b5922f600e87650c124cba012c509004922d616682de90eb2a6c3128a9c9097074405693e48fdf32bc587853b194d1f762ea85bd04de17da3d1c6b70bdd1e763ab959307fd1e6e00e86f30dee6262384c237046a1be41d546e78a821c2a2d6c75b272516a6109938511b9168e8d082ab220115d631393e08a975f6c80045498eca3632192c75d0649141ebd58f1889a72094b8b44a58ebe5e321acc6bb06b106be3bc879b035d11ee3aa8574871b064429c83c90a2d07660ec838c882b084cbcb441389621962207c75507964d6c9889494864b38bcbbb4225842a59ba110c3cf2db900be75a9572805744041548fa6804b053446e401d805e00ac2078413003a4a74012402f9cb221d4207841509a6168c1928225121613bc09e86e70d06261450283d3005e15244fd847b0f42225c2d4822088f7236c110402f864a21d426982250dce28142d1890b027a26141e98415081e13bc34185ad005e104c72e89af06164cfc4cc82eb29961fbc3ee961106c224ba208c3612e450c962d184d310ea103c20a841109de04f437388e90d0623c448789770442104c20a821b29d20dac3ff95950fba241c1928e5d05d223e499f82eb11e9104620884a504420f14373894709a5104643a840f082a11ec37384ef0d061c244f0847b10ea105420784ef0d061c2429a81912b621ba442586e7041e1044283854b1411141ec519303096e22f428389ee8e1314d410787550f451b9e43a8e4c88f71b9c4d0847a8dcf21d4b9e447b8dce1a8423d46e7827a134a23dc6e709a621d4209841508f63974a4285250e1256f40c686e10a824cfc4c389b5133a0bac0a886b3126a0e2c1b096db0fdd11ee10786e709a6275c4ff88b50f3a02ec23d48b5881e1044226844f0c1202344fe84c311691c263418413082a3974a4285252b7a0634370933f2b621e6c3d087eb112e1c244c389b5291a2672373c5a309a621d42078413082a240c2778683027a25fc37389f5041e1a844fb85410eaa0f4c3d189f11cba26a4ade9477267e0bac4c946e790ea08922d1c13909a5166e31986e689a7166c43a891d044221d471b840f082a13bc9db81430d061a8447189fb130a281437184d3308d166e43a840f082a15bc27786830b36142448e86a10d5238dc47288cf0b460884aca836b1185166e43a8415081e13bc341891d0d421aa471b89f712fe27c4299859a92c313ac36c495d879a321a43ac96103a221d223dc40f0822105423d89a312ba12044e18fc288f7104420a89bd131e11ec7f784f31fa9270e2798fbc92bb103c2088413082a25724d1c49308f2268a4dec40f082210548f884f323ad268e2088413082a3f3c2798fd88ca712dc319865293431d74110459b8b3608824c7c4110826105490684f323f525de11083c7027a23c24b0c40f0826478a4aed1db09e6474a436c03b10d9251e09e898691bf1d5c1ff48db841a51622d4c6e30eae1c222d1c8df0a1227ea2cdc5ad0b3616a42d188db13e227dc371984692870adc8b3492183f21d3a47fc2b720b5236615b8fa691af171cb5348b1a9ee5a9a2d8c6bb06a9154e0cd83a289a7281429b89fa87770eec7064025a41e00948ee84811f8912be89c831b234512961e68220804b11e401244978076134a193c5db094900962498fda803b0c9cbc384af131e16c42a988d70b365e1c2d1860b0aa6)) (q (ReplayFast.packedGroup 6 0x154c1198d3d0dce239c12689648dcf501410d821312125e0c45f41e98292238445d8757046e08d41d181e9074a1ccc370819b0e12154c7b086e7280a1c2c106889911ce20141b288de8dcf1d5c297858111521ff443886e68f3b052447088bb0eae08dc11a83a303d20e9439986e103361c242a980290036032c3ce8f610ffa21c4385852f0b021b9e3738927920a14cc48446e78e161b9c486c53b13f1238611a89591316154c0a48233124e035c126891a8aa722ec0a48237046a0f2c1ea89690aa623ea45dc149046e08d44e688bb07620f244d98553121922ee47088bb0292035c11a8933130a09344cd895913660a1c4c3c8c91dee042c84d4985829208cc11a892691c3035c451c2c32b5d0fc61d783f08f3b1d5cc2993cb11450fc61af8cb6870f069470242c7af36271410a88d4847f035c16182dc829305244c380d7058623b416e80d705865ccc16f41498f3a035c16185af0b3a16ac11985a512822554488893f129e1d5c1da821b29521ffc40187fb0f2e1f3c4bb82dd029237cc4a4924f219208fc2169726847f008c11985a5088205ecbea8ee9088a26a4470417b803a008c2d284410b5e16742d58233089202344c2414981e61f3c06b8237004608cc2d28235049a24f465d814920362324a11826f1dee25248879553249d052600e82370466035c126893d1976253c2af85af0b3a16ac2d282c707e21ac41ad83550292055c1ae82c506f223144a88387127205ec818823f251923861199452915308dc119924907fe52a4109835d125622a447049878f3a06acb1d8955130e26824d4c485218d26864a0893f129e4f2c0c7854110061e84ad8498792aa1e7406b82c3128224fc9e588030f4225dc16e94e10a5e4d62162c0d707ea08dc119824d058a24f465d882d129623142b1948e92ef035c4b8c2c305bd1e764aa8237046a0e8c0cd88ed0f3a0f344a0479d81ae25c43ce824d122125c64ac893c8f3b08cc8018237216608d485283a303360e94370870907022504488894d11da0d9429d820d190e1e74a01803b0636171497f8d3292cb4294155900292c7035c119823521364344830911102160a1c793826d1231256611b8233046a0e941d1873d2d7d249e852900305564342464c233046a4294136901a918f23dc05e88aa9173035c11a83bf050e3bda459c235213522a61b2934f132d1e4e138900c8e371aa4437442b86f2077611b82330b6103f635086da81ef1d6431987932871035e38d80d701ee03f421581dd09722292215c8a905b6248c25b893081fb03dc06b871b01fa229416d80e3087a244448d89310c5a1cfc10d842b12320ec4450c627275510ae3848965130e249c1d688e70a6a4e7207ec0fd01ae246a07ec0fd0e36035c21580f68b3703cc173442b83ba036c3ae823512220ec445993e281fb035c38d80fd075a259448c40fd8e36035c07b80fd03ba036c3ae8237046608d4a5493e3100602ec428842b0c7e246416c870903ea249cc469413126510ae11a8f8f12a50776454892281fb0864454823701fa4e740ee89a50e12279429a85331202528c4f641dd98fa12542cd40fd91520eb44b289a5127e08d407e92f5055e0ad481140fd846a0ab4159902281ef035c45c892a81af22e438d8237046608d40ee863f05b2035c0fa81fb01ee2284215894f138a085c07e878f10022564501988d135a0ec41fe835d06ca0d4c4cb40fd846a03f4459c0bb1f1d10ae45080f7046608d438d81dd0c7e0b6406b821911661d74463924508565f14427806d2729231e16d82350052006c46380cb1f1e14fc47648c7846608d431f82d901ae1d7446488c71f1e258c05d8965075a4f8a463c5af0b3a16ac2d28139118d258e11a8f8f01764f8c1d883c311a604dc4b848b38e36077407b88b3116f18244db48b3846608d416d863f05b2080c0f681f507f6510ca3389a0914303dc38d81dd05b6229c11a98971f1d03de38d81dd05b622e407b88b705b622a425888b281ef1c6c0ee863f117212fc4a789c513b203dc4ac9865140503de38d81dd046618fc11a82d901ae12fc45c89d91142271410b894f10061e444b188e100e603dc05d896a92c71c6c0ee82db097e22e44ec88a1129e00a400d81390196242405e860912c5259ec4683e29143077438d82db0046006c036808f02721c6c11982351172271410b894f0c7e0b6406b8977121222843c7880124921d44c3149598eae622a4abc7610cc515d63b2986283bb22e438d895703ba25642ba8235312e3e3c4a7457591721c6c4ab81dd12b2280445489e70c660eb42d5802908d227144d7894f06ba15d24acc3ad0b5622a4014846904660b9c071843d135e18b44b3810b2f3e510c4da81d50da257544ac4967846a3e3c4a98941273a086c9d5847d092a3f5a4abc8b90e3622a44ab89eb096228024abc8b90e3622a47df41dd803a1c6c4b285ab115200a423488b90b5e167411985a5046a006c17380e3087a1d1431689572886042c8f18f8f083e111c4a489531282253c49f808d302a1d6c4a881dd296a25324abc5ab0e3622a4014846905ce26bc071843d0e7e1cdc4b286d10e2e26a44da895712cd26d611992d292cf254c4b3944b140d26be11997c9134226a608589a3aa2e478a4d0c9a1046660b41199824934308cc2f8982d04e609e4805499d938a235428489be9333) (q (ReplayFast.packedGroup 6 0x2ec0ea94e1140618a415d87cd1002271405e83ad0eae22a215dc0bd075a035c15f82c1050e26041ed89ac83d302f40e7891302930524956894e829302f41d6814903d252a44a041e981ae08dc1198cbb127a09342d7859d0b5616943fd87cf1be6252431e8cb92e4d05260a480bd075a035c4a5893d049a0544359894129520d94b5a87fe8293049c05e83ad0292250410d94a9100621442b78955127e07a423d87090a6625320a4c381024e02f40a183e4824f02f41d680d7024e08fc2ab95b702920a1c4a0894f1292086ca54875d0c6e037440182c510a2093449e81e9096215e20f4c01d046e08cc65d85af0b3a16ac2d2882d12a1052611f95b70aae08dca5180bd075a035c119899f135a269410d863701ba0b1412689891976269c0a493df0a1220b44694149846e528cadb85570cb1049e06b82c305ba08dca5180bd07c20eb406b85572b6e049c0f48149128252ac4a44149817a08dca5185572b6e0f8409381e9047205220f4c0bd075a035c4d689c513ce0daca1187d10f9e1fb43fd88a907fa1c849e94149ab6e02f41d680d7046a05244dd94230fa21f2c15d80bb09623e3a0a4c0bd075a4e92093c0bd075a035c4c08973295625e205ec0d70586049c0f482e3050e02f438582dc817b02f40a493871256104c06b81e905c60a1c11a8127221612c44528977017a0524adb89228827035c0f482e3050e08d409384bf22150b8e0a480bd12ee0b8cadb823e85c7052405e85ab005211a4b6981e901ae25244a68413270e253a0f4c23f046e08d40a4935303d226c4093893f0c4e258a0f4c237046a05249a98127017a00a42d585572b6e26b42348659133e5b4c4d585312739049e05e8237046a05249a9823f024e4e1c17181e90762154cadb865883d308fc05e8149024e4e1c0f489c52b6e12c44dd4659935a12c44d242e3817a05240939387129e08fc25e84b112a656dc4a4412785c608dc11a814926a624fc11f80f3005208cc0938383216a456481a85c110b23e5c94e928d1e0d049e2d580bd047e087c0a4812705c608d48118233215600a494e8eff04da2442171c2e30c4e08d484582a722550b8e11b823502924d4c39182e301ae08d44d8828728890b8e39180bd02924e1c11f8237046a4d4c01485ab2b6e11a4b698659135a269417189aa8e4702f40a49387047e08dc11a935301ae00a42d5893f12a6253cadb84690e46252232cc0d7076227144dd865913811c8eb6986591299049e2ac81d72482513c093457f81ca49b22a9c9b1097a26b20f4c9c9097a27120bdc2370466052c0a689171976249205ec0bd11f605ec05e81e911d905ee11b823502924d4c4b640bd82f6052405e938b12ed02f605e8237046a05249a980290036229c45580cb0aa502f63ce80f3046e08d40a493530052006c06580bd213624fa05ec7f10fa61e740bd80bd0322158406b820b01b205241fa857f0ef2079c44587fb0faa1fcc49e985307fa4acc391833f112515fe11b8233112224f465d894b029a15fa448c14b0aff15fc46247f182f622440a48237046a4d4c3f889aa91231f4c05e817b02921fc44a640bd81e600a400d80cb0416035c06c8235017a3d84a53488b81ae03641fa823704661de43fd83fd06ba16c23f8c76328311f4e0798237046a05249a9899f0052006c065855312811e763ce83b3077a25023cec237046a05249a9896d133d1b9e0d28dd487134d3c46a42c5a9524b84165417b8dce05ec11b823502924d4c4b6894082f71b9c4a788ed041e08dc11a814926a624fc0c7817b046608fc16290b3071223b40a480d704662504a5488030ff61fe43e78df3129225dc28a84590f3a253429f854d21991e7629a888a858b250448894a9058a200a373c17b03d208dc11a814926a6035c14388f70792267a0ecc03b063619a4a7c417b83b208dc11a814926a6035c16182331282253c48882dd05be25b43ae90a51152232412687fb1dee24f43e78cbb284605ec927894883b308dc11a814926a61b9c4cf896d03b208d411b814926a61c2c48c46e78dce0ef411a979f01863e1a385c235130d1b9e373890901ae25c411b823502924d4c06b859d0466169447d896d29524e7c6d490a520361fec48287cf0dda239ca11826b04de232448090fb221e3bdc92784492af11b9e11a80290036032c7b088b3046a600c8154553846a0ef484d41d9803600a40658237046a05249a9896d213505260ec8553029207a611a894683b3035c0a481d9050e154c11a86e683b307640f488bb0a6e14f44d584251359076645d81490c5205240ec8553046a426c0e891cc8dcf44440a48629117507660f485531176052406b8029046a006c37388fb11ee0a1c0ec8f610196042c45c88c911cd076637287571bd20764a0246e783d2154c45d814901ae1e744cf8287031e50243f987f10fd61e843e98891311e242c45689c90e161b9a3cec149046a1e74bcf8f608f3b052406b88bb27961fec3f5940910061e840f485530f3a231c0be479d829207a42a989628e17154c0a48235003614549c8909a8dcf508c4dd41e98aa622ec0a48237046a1c241d18959033623840f4899511e6083429d8c872ff2500a0f4c79d046e08d41d287330746066c38488bb03d214bc9c689270a8224320f4c237046a0e8c0cd814903d202ec06b88e111761d5c0c683a50dc2) (ReplayFast.packedGroup 6 0x74a4f48bf803a4bda45cc01d256922de00e931a914f0074a344709803a49da36fc01d26a116ce00e92fc81ab007406a442b803a49420a9c01d02a50e2600e9252806300740184353803a16ca160c01d250a186c0f141ff89c213fa04cc23704660e244c5401b81ae0b0c16e801b005202641b28940824f1ae435486d8813300a40ff809906a6006c05e83ad01ae0b0c16f8941024e0b0447690f5041a0ff43ff87fb0fc21f3ca618df31296252465c894486a702f41d683db07ba1c244768955129a250410681e9a79614ec0c895228133006c0ff8029017a0eb406b82c312720d8416f82dd1282049c476820d07fa1ffc3fd87e10f9e10446f9894b1292493c2168944803707fc0148237004608cc00d893d085624e404c8353269e23141b7897703d2229c04780731dcd07fe0ff80d7049a10ae014842b12790b1e3b28934858302f409383e883ff035c1268029046e08cc49e80990b6107a609383e3017902661bd81fe805302f40f4833301ae00a412688bf12ee026411980d70052093411f810b1d9240041b288b6813308fc04c810b11a9026606b8029049a22fa014c029046e08cc9a7823f03d208d416082c71ffa0264046898c858f02f41d680d7050e262416383db0e1223cc4ca88c913150b06014823704664d3c0f480bd01ae1b7c14382a913120b1c1ed870905811b7e11f8233046a22e485182770dbe042c45f48b9847e08d4136826b1dea042c45c82b71f0922fe11982350a9608cc11a88b905560adc7ba41e981ae0b0c16e8029046e08cc46f934f017a035c161823503d208e445f88e1050e239c4c482df024e0fb4986988c91cf035c119824d06c2400245fc1e9047200a411b823311be4d3c08588bf06d60d844c541e9805208dc11988df269e25bc0f489728a973d642a5901291bf08d411b80bd01ae0b0c16e82df024e0f8c1f6988d03f21bbc1fb88df0cbe4be246fc0bd01ae0b0c16e82df024e0fb4469c7610cc605263a2983a805308fc0a481ff0052042c0ee80d7046608d446988bf04725f6c126896e805308fc0a481ff0052237a470c233046a02647fe48df84665ffc46a823512d622fc13888d19eb2152e1588ffc8053035c161802900360b7c09380d2858f02f44c483dd13350b064c588f312ba26520a4c0bd06660b1c11982c1200207740a481e906e22342160c0d705860b7416f8127058e02f412682c107ba1c241a9814911a223cc4cd899506e2257405d88be86a7035c16182370466169411a854a8583035c12682c305be0b7409382c7046e00a4119801b11be32ec1a982c101a646e204cc235203209c404c42c181ae0b0c16e82df0216516c16048df81ae08d40a4898911a20a1c1b89018858f035c16182dd017a0b1c085833311ab08cc11a97ff05561b7c13682772fb51b7e11982351dea09ac77242c781ae0b0c36f82c728b60b7a36fc023046608d400d86df12d6025446a88b905560adc7c2826b1ee922e611a895b1171235606b82c3017a0cd471182de917308cc11a85ae8dbf08cc11a826d2f7e16be85882a91f050b1e06b82c305be0b0616080bd075a035c01185a5046a0b1c78b842b133a1b7c126836507fa1ffc3fd86090fc21f3c22094c31be6493c4f142c18b5e0b0419980bc858316bc45c80230466006c764808f02160b0400d802304663b2404780d705860b7ca2d88d525b207744ce83650dbd235606b823320924004215824d0dbd16be0118233003607fc76485af011e042c16041ff81ae0b0c0ff82dc8b5f16bc0ee88d391a623441b7896e91a70da41b088ca8dbf23444c88509132d16be00d802304663b24047810b117d07fe06b82c303fe049c16f41ff803a035c16180bd05be16bc11b859d04660dfc1f183ed0d765c441ad81ff0dbd2326106853b12ba0ac4a0148c78426603245cc237046632ec45c837f0036008c1198ec9012a035c16188c6917308cc06b82c30046006c45c8ec9012a231e45982de917f08d4b7d48b981ae0b0c05e833510de0b7a2a5c3532e2a07cc39e83aa83d3035c1198235049a0d942a5414981ae08cc11a898b11aa09341b4854a824f049c0a481e90272008c00d8095117218243b280bd0cc61cfcb668335115522e600d8023012a182410f80bd046e00b411985b10216041c16088b302ca22e4a5888bbab960f9245cc2331aa2163c1398d3a9167182435c957e858308cc11a82c104f209ac7c082a9215d0b8e7b790290562427a160c233046a0b0415490a304de440a160cf7704de3eaa0fbc1f712410aee11b82331a3107a609381e902920b8c3048765258202f4119823518c25f0c0ea82bb05823d42171c2e303d122b61e588de913b1bb444e44a38436128a2d5c6b50b5522aeb1c80bc8603067c18048a986f238c2452c155314d19ce10d8672913302b4ba547258ace1c92448c6b530c1222e3ae8c9690a702aca4b44618c82118234ec11d0d3906960d28e1e8fe7069473a47f1834a35923f6c1a51a451f560d28e7a8fa7069472947d1834a39aa3e6c1a51cfd1e760d28e708e97007416180d726c103e610c80f88e471d54a324721882e5faa385c63f0e951966be38d788373084c0dc45ab8b425be22bcc27b2e0d154e31996b088f709ecc00441381da5dba171c21f017a073c2ce801b083e16ac0888cfd10a50b06258853d13d90aee0a48127017a)))) (q (q (ReplayFast.packedGroup 6 0x13a40898de71a9a37646e786670b8a339a4e5c9c51146334c307830f138215942b585690ada074c0218189028e579462c84e9004e37746e789d91a52374c2378dd68eef1ddc66e48a3990e228c6bf8e1313ea274474e860f1bce272c66989c10aca15b42748e3f007e32dc6728d012cbe3944a608809102627e44fe8da699cb228c6bf8e1313ea183c6f38cd3061e1d040fc826d1a1e369a4fac60f1bce334c18789c10aca34ec6ba8d43008e0744af284e9031238fc680827b1aaa274615a8eae9147274470589d113ea183c6e58d571396334c18789c10aca15b445180432cbe0624af28e0103a213a468a8dff00765304404881313f2360c4fec05d2aed228e4e889c10aca228c2748dfe914727446ab8ce5306620243ed85c50c1e372c6698d19067a0d1c6c189fd00a60954451953a9a3327444fa8ce5306620443c28d1902ce334c187837e9a33355c3078dcb19a60c3c3a081f919ba343c6c14cdd806e014c136807a93eb183c6e58d57023a334c18789c10aca34ec6ba8df71a2a0744b8784e9031237fc672983328d657424e8c9cb0cce334c307830f138215941918d4d023a275c6ad85c313a235d468281d12e1e062466d98331af6203438095a893a30c8c4eb8d5b0c1e35346698cdd1012204c4fa8d450bc60d1cabb9335002a274266ec5c30c1e3534669830f13821594c198cdb00860624af281d11a0a00f420c49f5864635bc4e5856d19ba2744b2f89f499bb005452089f593f235724e8c3231396275c6ad860f1a9a0c3c4e0856513a227d4af281d119b9343e1a393292b8a522a66ecd05090e359a4faccdb3066203441b88110f0a2024409803902ce04e44e9805313f2279c03b8d5d1a0a03cc6c28a4093a7143472749cb938a35ac74683231c0d27164e084df0ac919b601382a28c1f183c18c8317190e35fa307c2e913ea33743368d5113821594275860f0cda35fc0e984df061e35ac6b789cb1a0a274c2748d5b0b8600f462c8a41138a357262cc01528fd274e68289c10aca137c6b581670312336c01a89d71ab660cc4048811104e1e144e98e4f13cf014c62c807693af27042748564939727042b28d7b0ad215b42748d5b08f24b9c6b049c5a6ca274a336c31b13821594275830f05d219b46a189c10aca13ac75784e9092638fa336c9c10aca074c3a081f9008e19b2307c9c10aca13ac66e860f139637ea307cd751382159427582e90c1e275c4e08565008e074c187874103f219b61f193170755183e4e0856509d634ec4e28df709be08c46b58d7f081a19b44f386fd0d1235ec43f860f10ad27d664389f51aad33761ae8cd38e8e321c39c86d8996f27042b284e91aaa38fa64bc2ab1d5d321e4e084eb0ac9308e6118c250a6630a263ec32d134d316607a8d6694a70cfc17a4a418ad615b451ec5e108852826504836f06d62a9a504ca6b06da2dba503c043028d27d64fa8e13062e379a502cd010636337a501c5e30c1528066fb85f293ff15ac2b681b293cf35d44f349fd9b0609b467249fb99ee337467989f989e64a4a4fbcd9519e609b4abd49f586360c8c6e549f18312025a4f7c5670ada28f24f6c4f3194127ae2e2831b2fb1279eaf98d048c1f183c3088d612b5a35224f2c56b0ad2378cac58e8a93c7199433395911ad527865208e7293bf384ca798dca93b714246524991849657e413a8cda8c6f084c4c842c581ba18dc16249d99bb213cc6e849d79a860c6c68749d19c1635bc1918e9c939f0104aa78092939b007c04949cb86363542112c14d0449272602980550f0d271e00a954e938b16e42de8d7e9387199c3348e272b46373a4e0c9c11386122423e8e54938739a42388e7c938315a42b692e7138235042458e7c9383122424a8d24937f14f492249bd8a6214624ddc7450e6e191432089b78db21a9e353869906a526d66e69679291126c64d88609136732642848aae9363182464d49af839a49fa4d6c6690b7e1c044d5c6110d2221fc93187d9181d26a607480ed1191269e08e8d36934b171c9b449a1834e1be4ac083a7102a4a6c72e499f8dc20eaa4cec4bf0a7a4e724cdc6b90db1265e80b82b12071265615890a0932305346e14911803624424c6c0672c3d262e303860106a52626350875f1139261e29e8518914318cc450470f8c121c3a4c2c0ed006125e606380c902a525de266949b0a9a4a024b9d4d730761a84aea92f892e359e4255989492df12ecb50485d8b960124222841e907f1b8c1f984270bae126c42e883f277925b62e2832104f25914a7a824292d74b6c97386f52c62153c271962492d3180c3cd894903510e661cc83e687430e840d449658dda1c5a4b1c0a92e7d256e3a287370dad04d62a3858103d6526a095c12b026917ee29e8e188bf317ec2c285f88bcb1794c2b495986d65aea00ec01d1a7d255600e8d58905300744144951803a334a080c01d0201078e00e81e28e5f0074397494d803a294a4a4c01d1c51251e00e8c588bbf00742ef41a1803a06824a0c01d311124fe00e92e2927b0074a1b4935803a61ba493c01d3071249600e9884924700749f74921803a627a48cc01d307d244e00e9898921b0074bd9490b803a2542484c01d1fb9241600e970492030074b0648fb803a5c4247bc01d247923ce00e94ce91cf0074a6848e1803a534a46fc01d297d235600e93fa9193) (q (ReplayFast.packedGroup 6 0x203c2ec81112506530471545d98ace15b46cc41f98016159c2b68df7139209ecb0285bd0f821eb4079925f0bea19344f04115822a01ee66d89c10aca07e434189d719d600fc26f8cf30cce01ea0fcc9c10aca13ac680411583f2045466945d7832237c208ac1150bae176433486671382159426f832b1bb1175e08a89c10aca1d1c19b85491afe13a42eb45d993ae002cbef8d5b006e17142ed41158016045436886090af600dc4eb85d70b8a17644e185db8d1e221c3da824704da4ec497d45d98da218242eb85c5006e002ca6090c325862034334866710be1a4c37e85d90bb60ad44f245db9c0e568c6e545d99382398c2b245d7801638fc67790c304da369c64b88b51b8915ee0058d7f13c65f7c4eb8d5a83f327042b287390e8e07e427586d48a1b175c54941f999a6080c0f881f901761434088800b0ace15ec6178a4706fa2acc0398b828af7002c4e0856b248a30742aec37d0a4f31ec2848aa68a1b02ec00582030ace15ac0f880f50222291c5218a390a120df450741f999a60fcc29382030ace07c42b681f90aba126c286857a8abb34949418e208a1b15a42b6928325ce386a1f9c00b0ace15ac2b68c2b19360df44d941f999a61b44005803903f235fc4f192c283f300e466986d1001615ac2b485c72982203442f81f91a86563434741f980725304406885f10221e142e38cd30da2149c02a83f30a1a15742eb89c10aca07440fc45d78016159c2b58c2d0a1230ba0fcc00b0e8207e4199832b074e2bdc4ef455d8ada1574557450d82ce166c03b43f380725304406883710221e140058cef04da334c2938055138215941f980770a1a03cc2eb837b09be62c46ca801f2495175e2b3856b0ada15744d843f3807253044048813001633bc1368055138215942b3807307e614242798c2f148e0de416d932909be36521f9c6d1001615ac6168a4307e60de416d858d26524b0c6d3455d9382159c559807709725f4a293c9ff0016080c2b3856b03e2390c2938d1d022203d45238a431472142409e8a0e8a4f27fc4eb8e150ad215b4973846f1c81131e00f98b0851b00dc13694da851316fc71c407b801633ac9618d008017002c451807b061e27042b284e903a6316430781151482374470a89a72c1e347208acc872b65002e03d89cb138a228c669860f061e27042b2828d0016376467981d318b213a44d395e5006e389c6958017298235d440488112aee1f6c3da8d9513ee09b4161928b19fe36e2005c9cb13a201ec1468289138a002c26388a3138215940e98114898f27042b28d3b0a4e13a46754115851227444fc89c5139601ec146800b19a6183c18789c10aca31642748dcf2aee3622005c03f2982202441389f909e6228c669860f061e27042b281d318b2176c33384c90016044c1f9970f1bee34ec08a8cdf2aee27ea08ac4f3007e530440488270cce132400583f31bee34ec08a84c7101a20dc42f89f90b8e334c307850d02de202cabb8cd107e617642eb89c10aba20ca405c80b1a1120ce28586890dc61d5442d883f2901202e2498da48bb7321c669860f1bce34046d385272aee34ea144c28d00f6272c409880929fe206c3da87bd103208ac2048c871146334c307830f138215940e98c5909d238fc6758dcf0b8a199c01b8055134e346c6ba95771b12176c13687a704b248dc30682c305124dc46d6428d93821594aef89d11396336c4e28d6b0c1e35346438d7f00f6228c669830f13821594c198809102627e42938d451a7655dc0e98c5880f727444e589c5190e27042b2816709d201ec405828d1afe35ac6ad8cdb0b8600e420c8809101a204c41b89f913a50a364e0856509d2059c6438cd3061e264471f8ceb1c4e00dc02a84f30cce1434419883b24c6204c413878513f20fcc26495371b1217440068239068e098ca4582c3059a0e041468dac9323171c01f8419101a20dc0b389910a1a33ca4c8c5c7007e1064406883710221e1440492630276228c4e0856503a6059c669830f0eee54dc13d82391a7614346ca83472aee522c994801f2b420e04161876d1b724c74695480b939627042b284e900f6059c4e889c5190e183c6f38d4d1bb228146e79833101a20dc286407b939627042b284e902ce2714643860f1322202c03d8a051b9e1ddcb01480b9c7e34043bb95c280f704ec4e0856509d2059c03d8ceb1c4e4bec3338cdd0f02217c2e289c10aca228c0e995f719a501ee2e28cd3007e1064405925f00f627643bb87871a762904abb8d8a93b357fc6768a410fba34ea03dc03f083220443c2880924c6276403d8cd7090e33c203dc04d007e1ddc03d80770f0e562411c8d3b01ea364c4518cd3061e15ac2b6935d068e522c9948381071e0b0c98e8dae93b3007c45189c10eda15924c8c9cb138215942748167190e35fc6ad8d5d19b6393c01c983300a620443c2807b00ee26440798d3b1482279c00f98b11a0927464e58d6f13a2059c67b89c10aca13a471589d91c921dde01b8777298127664e0856509d238ac67b80370c1e37744518cd3061e15a42b694c11012204493187852a6e337413d82391b2e34ec1a395772916491c994801f071e169c1618dbd08da184c72d49d18c1e377408e88a3138215940e9830f2e1e13a46988e2b09263a624e5c9cb138a321c4518cd30c1e0c3c4e0856503a6010c0c481472bca) (ReplayFast.packedGroup 6 0x1754aa34cbd927a081265bc11d006132ce08681050409327e64f8f710b6e3dba64fc5bd0b823fe23f7d0730fde41c264dc75f192f035438a4c898d52558a643c94908d930ee61d8a2e990b25242924c5782420592628c7050e0648b261dcbe309722fa261ac3890a0130ae35c96f69813078c1464abd816a02c43c34ab9a10a488418d9152955f1ce418449698042008c00f85fd12d107668e48fb720b6450cbf081d893ff27fc5578fd50552447a557c2ab056e3e2a54ac65f2e3911b630c846c85030d941268280951b0fdc3cd845294a70f948ba4a41856a28ee1598ff2940b068c3c34a019efa09ac7d149ff9eca41dc158901e8fdf15c43f749fd834623560cf803089fb13f4a2e40cd808e05fc0c2883f11aa03340dd856c93f71d3cb9d49f791c204424fac3f902ae08124f9d635074927be10f85da93cf088c071820485030a04c1092b893cb2e1450f8b831af237d229dc1910ea60f5429d9495276a4d5a46ac23f107e011c46a80cc93c71d2c16c49e1859a20524efc31514a527660328061040907d60fa92e52482190425649d78b7249624e9c7d90fc9274602d808300b215aa4e5c39b04092726a3594c08b1712cc2c549c5837608124e1ce11063637224e0c043114d201e1af8806936702cc10249a7934a2fac3118bec934b189c3148cb09323081449e88a6931b1b140b1969b1b0e00c447081a3040925ce2e082428017002c4c645e580161792478c00b12e50b0600582c091af002c47848b98016624a453c00b2cd1228e0058d38803b002c00e4887801627ca442c00b18ad208e00588228d57002c35548818016585a41fc00b2e9919de00586768cdf002c337483580166162419c00b2469205e00593829017002cc4e478780164a223a7c00b2c391d1e00596288e83002c985473980165092307c00b24e1176e00594b08bb3002c45c41238016048a2d9c00b114d163e00594348af7002ca13456d80164c022b5c00b253d15a600593328acf002c97c4565801616ca2aec00b2509152600592b08a1b002c93c44c7801649ca22dc00b24e9114e005874e840b002c102442780865762146c9250db10a2602095f08507002c4c6843e83e3002c30b82c080f7002c99088150c3a02dc11a8049259258c4b2a926f19fa53640d3821f24e252b2005c1f10506121c0f8807b001627042b284270512171c01f84df08b634ec1468cef2982114c13c880d10be131c0c48def1b7e37ea263c45b1a760a24146858f2bce01ea22dc56d00f6597c4e085650512137c0f8803f0082002c67794c1218620243ec845b1c8a131c6c5823300ba4ddc19e82f51ba2047401880ab2b9e36ba263c56d00f6597c02089c10aca09ac6f581890216131caf8445b851207c401f94c110121f64409800b218627042b295bb09be116c72b850d1b1e27e472d450d9382159426f95bb1cae01ec020800b046601749bb833d05ea374c08e8031015636d41558e6888b707c42378282884f35040f884850505108e24d842685130a0c0f884851af50a0e7398289050613cc4e28e6c85130a2469d87871ace0a360f8800b04de33ba144c07b0ada597c721428383e20a241418e552b7639f42498d248513002c4e087390ace15ac3a3856d186a32cc35486d906ba4914642428383e2002c2b5856908f2116c64f8c3b050604f455e42838ad615a42b38cc1001630ec4e087390e8e085435486d50a9217c43298cc283e3275c0f840118b7200420f8ce2b190e01ec39c856b0e8e15a42b682832b0e38540f886d90daa025cbd1828906f24ddc6c4850d051a2ac45508a6b09e6093471384231519143639c8c870e8e15ac2b3828303e21b5403d86d905120de49bb8d892f46025c2b695871c2a15a46508c53170613cc1268e271816108e26c82db07e716842cc860a851b0de41ae83f3138215ac2ae850916fe31441268c0905b656d49224289801614320f8cc870e721d1c0f886d885070a0c0b3828d190e38fc4e1800b0a1e20d4440828885070a346438e3f138601ec036800b0e72159c3a3856d084630dc55c86d90daa15241bc835d0be2597c65e8b8926ee322470a8d890eb6084c2028eab0ffe205c3df885f0506171434744239c42321c71f89c300f6002c2118e1500be290469d85b90d1e220492f8a010c9e38e2211c28d0936386cad68dad1c72002c6438e3f138608bc2df861108121a3c43f888510ae20e4211850a851b321c39c87470db21524710828d096215b403d8739190e1d1c36a965f1c2a1b6471f89c3001615ec1bc93771b123aac40b885f05130a24347457b801615ac2b68a950a1230d2146c07b0016159c2b6837d011a12c44f798a1147507c60c4807a822b49a4af1407b80f6045464381f104ee002c4e085650af605cc677828d09d238fa146c11503e209dc0058cef138215942e294dd051a015427492fa8af704540f88277001627042b28cef09d238aa101c667134907c64e0856509d615ec66d4115822a07c410189d71c55080e7398cf71ade002c20b85c7089e108472497bb01ea176c69841f98f5a497c6fc41f19ade33dc0fc8d3b001617643d981f1040638ac9418d3125463a62101c00b11ae342c1368d971d320aacadf8dbc83e339cc6b78cf703f234ec10181f102224a0c71585db8ad215b42378dc68bb339cc6b78cf703f234ec01b820303e2))) (q (ReplayFast.packedGroup 6 0x538477b8db52149351e16d86030bfa02c49278db11a8e02b4119824b2652321c68386bb0e8136de3b293290cbe202a6a3c0b10c1236c4941829f249e0b6c40a8d471b6e372624282509b6f03cc0588609249e0a7c6d8928305b620546a380ad0c0617f46db865f0052321c2ae8567090a38a26dbc2db102a182494182ab1b91351e1558d312156444c1368d469b630aac15a86030c121d9405882db0cbe04346d88e2704664ca49e786bb101600544ec8a8d12d2540c0e0841f1c22442a6d8d50f1b6211cc6db4e298b820aac85390fd22360c84bdd4e279c4e02c416d829f249e1824079945b1c5238b46da928308e64352716d2831c5711cc7954e2981e638a46da928321ad38a69418f2c9c4f105c16d829f249e1824079945b090a1c846da8e049c37386c8764e21af6244ba70fd12b054e47025adcb5b054e38f489584832231386e87190da9c333854bd791ed25a6385e2e3953a9c2b1c847984def9bde46d2709d023055e4162708d677090a441a706c4e9210d382e02480d29c0f41e48344e05a1ae11e48704db585565ee41368db49c0359cc8364dff87da0fa46fdc3291ab137de80c82af207937d67fe82af200537be6f782a71be311bc8914def88de46ea6f5c3210f8137a688282a722e52d0e85882a721a11f2685882bf04da1f245a197a716f9379eb9d84409b97042c7814dc9890a3be26bacceb1aad351e5be8b4308f260da698ceff05563b624d8cef905563b4a389ced505563bea14fc10b01631824301829f13624a94058429f8c1200a438992df053e30349788d310d761b2c6258d9693631824014871327824b7c8dc829f0bfa55c421d874f0d7234c2058c713053e493c304802925be46e430185fd0cc2197c16d91e313621b2c2b38d31190e087c05881109363365c99589b0922f0d9c48b4d318c0617f4330865f1a62235c6ba8895936a426a389c713112a06243048d3980be31a60218094912b18240148603053e17f4330865f249e545c38986cb1a62478c0c49689190e202c1bf83332136035462e4713aa2e1824014829f0c060b6c083810f0bfa198432f8d9723c631a404080871a72557c44a87129a7318242fe86031b2e31a464180b50f0d00a6014891e9907131c0184c69b03226c6625880b0c321afa14fc2db0cbe198440a82350c0617f44d886cb1a620a7c30d845313464b7a4d8c2db0cbe198440a851515fe180c2fe86091b9246e4a2d932b00fe31a49948c4b11b236a44d88dcb1a7131a611a880b0c361afa57fc2350bfa1824634843b0d722a324dacc8315fe2bd41df8b088d8b1b144da85492d3523466cb802f04ee09c446897fe912b351c44a8d769a8f0ac415b8d468d7f0fe41a986bf0e725c526f1c05f02013776334908c88eb3dc423a907e9bb3186c2294dd79e9e09dc84b4a3ba38e28ec84b4dd5a10a487c15b8fe49ba73b1c23a8f3c9ba33d1c13b908a9b97372cbff826d056e3dda6e7cfa12eb137166e28f5f057240f26e5ceb71d9e0adc78c4dc9902a268a6e3c2b31f59371615a82b71f3536fe82791a922fe080c8cd4dbd856e46526dccb4d1b6b2dbc5c18b7d16860f0ca554daf816600c2171c27d04ee0b8a6d6cf6f056240a26d4cb8314d614245bf4da7973a5e445bd4da5a2e60ac487d4d97affa365c15898289b2f3d7c1558f8491b3468446c90489b2b5f5463082b50572397c7584aff87620f2c57f4c8387920f541de8c6498d30a7c14e859f2e6131766348c83077e31726c9c7610e2d31a61e583b118d1363e1e183cf07a22c226c6d54500f9045608a8df89b172a341f24d8983da07ec075818b0086024a6c3c3332a2136161c783070b4e57ba6c1c6652fbd360630f83529abb0fb46ae83e89aff02cc1514b7394d214245b94ceb843e0704064874f19d535ee22296312ebd1bde37b86f313150fae2fe86032f3e2a342b283ea9aeb17f4546856507d133361d586f31a55258e02389628a77189429d4b21999a15042998b209adf1d1439b86d89ad7360494845058bc21412698c3f708a615246984d67826600c26b2c6f30755342e68588849ac3249436a4d5d86520eaa49fc0c7127d356e0908aae9ab31be4b484d57907e034a6a8c63903c65c7a68cc01f1a3135361d583e89a93002c2204d458e7a0e4c1ad4d4387ca0c0c4f94d4187d243d41f14d3fad9a357c353837e9a7b1d7c405437786ee4f9a69dc56904cd34e682290410936410a69bc4c70b65323e6478c949a631bcc1a9440f8a66103a647caad0a12323a695c6f706a51b0e0ea927e8d7f1b0c35f8352872b0b0c06b83fb052a0e540a982049a533c041558ede8c8f0b0c06b86470c8634960f196cc9a4718642294d1d852e0d4a68dc6c90d9e114a68cc02702c9345618d8f969a1f1ce49234d0b872a0812293c52718fd342633e86fa98c70f5455640d5817a035467844fd80ce13f2583cb07077a318a2ddc0390b76598a682d26f23c5340667884a58e7a1292467c0ab119e0a72065c0a9019533fe05e876112321c5a67bc19b2e1933ce05496f29067092c6838205085620ca678c6a319db1d7c38b4ceb84ce24f4215820499cf2d341e88b8699a31cf439986d69603339c6688b0099cf0f2c1e48b1299cb59341e483cb15a5337e0b2820499b704745574cd7924a1592669c66f06a533461ea8c829987176cb9d4cc180a6) (q (ReplayFast.packedGroup 6 0x3dc47ca82a71f760ccc0a441838e8a1b744e4909b02920cd436a41498e8a1b74083810f0e7e060c1bf814907ca350c4f983492d19060e3a286dd008a041c087874d011a060c0148e1110ba08121c8c0b105b61d94331874d04c20114083810f0c761d141c8443b8f863fe2158c4091fd6422c91488d521da08ac2de803b04de4dc402b8df922b2218443487db0ed61ed440e82ed11050986058816505b61d94331874d249e1934130416581620b6c3b28663020e043c31d874d0e8a0594158804513fe0e4611a9745110a1b72158c16505b61f220b2d45b1c2e02c416d87650cc6602c083810f0e9a1cfc3a2924f0c9a10ec36e8e1b1ec236b42db85d30be62184432881310be059470c83e513e636e41f6976b07223d642ed856d2526060c1a4969c82cb1d1436e874d0e7e0adc1588ffd252613c471383e513e60fb4bb583910bb615b40c1834902c9389e36e830f066a0ca481694f3202d386e02282db020e043c31d874d046a5d14442c8851aa25a2221dce1b08763e3a70dc2db09f936b66d682ab056e3e4a70cc3331ec1385e05888d29c231d140148e109b730aac2e082b71f263dd42e985f304de21846dc87db011a207419e837e9c23255436a4e0fa45247dc23792db2429381e2de84689be311cc77e471f92d637ac6f7871f08e6384a6f7c2ab0b820ad4234910e9bd737ac76582af1da137ae15582b51ded379e89482ab2111301e6039028936334c424289b09bbf422482285b70ba609f46c68173210911a601b84689ba700dc6604dc99dae11cc76c4dc19ba63d1a6d8c33307c9290615585c1056e3e4c13d8a40998309d46604b499b62370401a8b489b8312348444db1891a3b626bbc0552f6935368088ed69a5b46148278f19234e33ee2de925508d12d6e15b82b1006a40a45a4c5b72cc52bfe1968d4c94830aac01b96631f2527a684d89e913930ab4159902a91ab3fac84582b32381221611a80810306081444280b311a9239e7b58a411f6d217604088e7106727f41f443eb9ed20ad47da426184c241b47b884872115098607983eb04c20a7c3e4c9ff09fb20548f1429fafd25aac69691e3102a11a4ab9426187d6043c083829f04c23f5424391d684c30a7cb5597e91a5a174c8f1881504a613f413089c90be9098613c826f1f5a09847c144fd902a121c129429f9f1e0a7c8f6446984f6598a1f5c3eb23c6205421dc48504a509869ea805d04c20d342cf8205016a11a21f5c2b71f1e3f0414fc81525ad02c632f82db07d659e414f86030bfa182405880bb021600a421d885d169220cc14f80b101760fac21d885d16921824014810b0c0617f457f86090eca202c3a0856709fa4cac3e4443b8c1202c4941860907d617f428a843b0d7255c4058810d053e02ec5a482830e8224360dd896887d70a7c30185fd0c121d94058924f07d635dc085865f021a00a448680ad190e202c2b3904f0b56312a486c0b1053e0fac845860920fe11bc941906c87d7197c14f80b1017618241f59283169202b492786030bfa1d94085810d0052321c40585670b561f26625903f090a41122d5c04712190fae30480b125060a7c6d58e06853f197c05885ab015a0a7c42e82db2cf20fac30185fd0c1202ec079810b00521f245ad83f907ee341c128828b04da23946ef8b5f05d62d9a5adc0b10bfa180c1f582db053e59e42d5810b0c1200a4419c83315ff18644a492c8906718243b2880b0e82159c35c84fd2ffe4caca2d8da9189646823e4ccfb0c32252423545ab8c1202c494182db053e14543e485ab07d602c408688331cca11bc12848338c1217f421d86b92ae20a0c3a08969038607045ad47c98c1255c400f87652e8a2bfa2d5c2db053e59e41f580b101e643b40858f4725a6014c42e8e1723d90a7e1f582db0c0617f43048765016202ec079924f1b620a7c32f8833015a4a0c0148c8710164ca43e482a70b56383c6a3c0472a8116ae05883eb0b560a7c32f8609106617f4056924f0c0600a464382db0eca351a67dcf3119f615742b38f572ffe22bc78c47c99b82446478190b10f92159c472831d220920ce0588609250620ca6dbc5fd0eca36da419c609005202c4086810507d616ac6d882db0bfa37241538de7279e005400f8def2cee20ca6f3c3eb0b560a7c70a8609249e386c1368b7d0962516c5c14dc99be244626dbd329279e20cc4b4880a9b6316ac92783eb05b618243b280b12a1e02acba295f50216186c6a3d45b1016159c99497ff16fa12c45c145aba49e0fac16d86030bfa18243b280b101e6480473c810b0cbe3d1c02a80290b5602b49418c8723da36dc40585670b8e4b4c5af919516de0d7c3e045ab87d6182407980b105b64804085865f0b56387c08692831cf203cc70c93cf2cfa27622d5cf4700aa39e43b295f50c36202c2ae8567265248b4bff91950b8a37aa1f5c2db0162351c2d5885d1b62372442e82ab102a042c32f9679056a17042fe86090eca03cc24290a7220e26c413697bb061e516c88a8b830ae2445c0ea83eb1b6b1ae46f34db185b616ac40a80b11a8e2174b3c82b50556182488990ab021634c4136945b16de2e0c247939c8b57351c16d85fd0c121d94058851508765c6c32f8aff1b621d0c30f85ab122536c63b2865f15fe043430485fd08761ae4ab8965f2cf20ad415580f300161d044b481c30382) (ReplayFast.packedGroup 6 0x1cfc31c843b017a03cc630822d19ca52bc6a88c5c845b08b414f85bd20c1126e05e82611bd611d413a85f910c21f6c690833d1a7d10ee05e89550e2d0ac605887650cc618ec960843b0052059408a849b056232cc0e08c890da9126e01480b105b61d9433197090c7618e4960843b02ca04542d780b10eca198c31d92c1087600a4086810b02ca045427e81c10be602c43b2866300520454085810d08764b0431d84fd0382126a2d7c5b50b5e070433845af8b5e16ec1f246718162045416d8165005210ec3b292c10cc618e431d97090b6a17ce1f685bb8daa0cd46af45b58e7e16d40ea86a130d916d60248d412cee16be39f810d1966002c1d58443046e058c69f44fd88ae0a0a24dc0b10eca198c87a802905b65c240b281152cf2350464487650dae173c1bf971311f511d660382b508e911c62db847088eb301c155910e88e317546c6429f845a0a7c8308dd31e4d11a60e78aff07d910ee39d874d0cc50ac6033815908850a7e5a19012845b08b484f42619bea0aac15a90a4845b44cc15391ce8053045405887652582198c0148de1011a060a014c0b10eca198c960802905b60454b3c864d01e646e41168260850f3eec24391b484c33184bde802f0bf2219c3c1826100a616bc8094261b14a01e401b8f70845b18e411a9745003e5d94b108457045a388a0c1c63b0c721d9416d9679021e017c6f09765011220f471181830b3a02f46e6833506fd060e3a686a7131a34fa0b2c7352acd00a605882db022a59e432680f302ca1d1439b873f0e9a18e431d863d030646e413097c31d6a3d846d680290bf2219c3c1807d02ce357c36a833506fe0aec6a84029822a02c441a802912a109860c191b902ca18f431c87370e8a045405882db046a5d1400f96212eca115c36a822d8b9a376a0c1c1650c7a18ec3a687370e8a02c416d81152cf2043c6f0805f011a0224223976509fa3d846af86d5066a0dfc362859d131905960588cce82930fa41f682f90755045605882db0c9a1d94331863b0292042c082810d02ca04549028f3720ee5c2488f874d01e600dc2de82a7198246dc86f82332fce005400f80651ae904560588149021605943b2866305b65c2408686390e9a493c32680f30306012496d822d022a098470385d3211641fc24d84711a9642744098cf309ce218485085b90bea31844ec97e684c3045402a9229213e485401b82a708e2473c91881d52e765f9c63090f700f257b4af141159e8e3d547708f3d0b7a0a9c2388f271ea60754b9d97e718c20454779422d81e640ac6e58e072265060e0588149021605943b286630c72493c32680f30306383c7038e012115060e96d8e1482cb02c43b2866305b60524b84810d0e9a05940c197e7002a2764116901f055e59dc82a422d85560ad4b3b9108830702c43b2866305b60524b848165223a16dc0858713021a04143a6864d01e6060c837901f200e0abc2ea8275198241546c684850066059c83281cf18fa229c6a08d5909d243d4a2d84550fdd060e2db82ab006e330485441658162052408587650cc60b6cb84810d0c721d34927864d01e6060cbf3801513b20594b3b871e82cb03cc32680b10292042c3b2866305b65c240b2924f0c76041431c81832fce179c0af801f0e9a04344ec822d002a098496d8e071b5509860798e072cee384a116c2330e9a37ac6988ceb1a82069cb11828682cb193405882db249e1d9433186390292042c0c1874d021a5f9c4ec801f002a179c0af9709020a18ec0798d291bce0594b3b8dee82cb08cc3a68c0702ca33acb1181a71a81060e204970901e6060c2db85d304c21c7c96d829f1c0e4994158822d04ea37e46c6886102ce1f6c42b8d21067a10ec2398c7d206613b433490808877377c1c8c33306fd0ac6703900b08e6402214fcd31050f37241558df084c3060c2e985b72e1203cc22882611c0e0a7c13a85bb14ae36345be9069203a0a1c0b3849b055e2d9c8339053015a588c63e8d58853f03cc703900b090a4012130d7091361060eb848de725b60594155847322410596239907c829302c40a481650eca198c16d864d01e6060c9028fd51e6e41dc4ff80350b7a5d14660801f2fce437a0c1c0b1029205949e091b90eca198c31c874d0e7e0b6c32680f30306179cbf3801f0e9e5d1401797bd19f63dc401a89c9213635041d5834705f20c0c69683ed0e160b8c2da966283071024630818304c20a7c017805519f63dc4809902b006a6294660877d0b721f6c33890a11a42138419e9091022e490c81c429f84c22054ba28dc1013633ec23a82b084c348a4bde88150875060e14f909f1dc216ec8364165829202c43b2866305b61934079818313fe5d1400f97e704c216dc0b28f651ef6374c75d41658b6e0adc76a8165200d09867e982b720e9060e05882db0eca198c0a493c123721d3439f81830bce5f9c00a801f13b21d3cba282231ec235041d582f92bc9060e204864d01620b6c3b2866302924f0439f80f3030620540178f8f1b5a5f0c52085b70ba6552c5ad8d8d1eb221847ad816714ae1f6c6c882871a42199419e845516ce312c1d592471b2d060e0c18c9f04c20e442398f6708d23af21c8cf6908d23afa130cfe908e63f7a0c1c2b71692510c2398d4c82cb00d4660414981620b6c3b286630c720594130980b0c761d141c886dd0306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac867428387f22632128c485091a3ec20ecc1d928b60dec040802912220b6c315863b0cbe1824145829f0ace17f4304822304a210fcba38283121a0442145cd0719c609b46a942518da2182407992f101764a0c28a8d5304a20a2c4e145158a2a18242fe86030e5d18ee04082db00522e8cbea9679053d18ae0ec945b06f600a416d806d011a18ac2f882808c570b6c046945b005218ac14fd24f053d18ae04687651725067e0cf88f283b31d941ae802912220b6c31d865f0c06182436585fd28b607641bf86c507f2202c46b894917d22fb45f389a30a662d6a0ecc63b28b6182416d802906f2076414fcbd717522f0c5f4829f17c5076616d8029122218ec603862b0a2a0204236945b0da2182432f8cd925064b7c8dc85670c32244c33e867b191a268c0ec4cd98052244492785150bfa180c040830f08da182432f80f304a21cbe3978566934729fc5f4850917c909466838d5319c62394128472f92921864397846b259219ec00f91b9191a1102236c029122217f430486030cbe1d9416d810b2d1233641bf86c510161af44a4924f08da268a66cc2db00521824036945b0be20de41404a058eca28125d1c4552cf25f5231dc765005224445d186bb0daa198c31c863b03c52e8e3b280291222281633189938c7218ec69f488783e6221a19ac32d2b8102060148081066a217469742c580522174162496780520b6c6948b2a90bb182459a4471a8b62cf2162c02928b655fc35c9660838b259c1f641a793264312040c2c5066a0b6c6a085fd01020a6c0e2822308e25f24a2d85fd0c12180c32f80291222069cb6b8565249e4bc4adb8db48537341c670827104d633620e2cd410cbe1d9416280291222071435d88d71b1507160408d41058a0cd416d93292f9217f430486030cbe00a448881a70aca1ae4a2d96d7249e56dc62c8440834f17f4304865f0eca00a448883ed07ca087c0cd8a8d0d72516c6a48cde8103350419a82c5034e02043a483f729ae0f92040c0870102041c08785fd0c06197c0148911038a249c2b2855d2692320c2ac8a0507c5071616d93d7105a021c0408107021e180c32f87650052244442e83e5040a1e6c08a8c831ab60a6cb1b41a78bfa1824301865f0eca00a448882db2f46069c35d86bf151a2e8a0d3c6090052069c1fb8d0707ca0f8c2ab95b72dae37b41358d62834f1824bd18107021e17f4301865f005224446a1892719ae159435c84fd034e0f8c2ae81c52691350e3b283ed07ca066c54686b909f9350619a8d2f8eca34b66af86629a53092cb3c8df3249e2cda685c10b305533866838ce104da353a67dd7c92ffe1214679d0bb1e1d3176824919f04f63c4a419c93d10650b1619a82db0eca317432f85fd058a202c35d9715065e20824adc10b23c50b161628c5d066a182440f86b9027a516c16d932912b533ae3e28248858b516c1624cdfa49e5b5a4adc02912b5321e5998a6306ce2cba4adcb3517522fa45e18be514fe312c1268509217d0a065eb8b3517522fa41408bc28a5709dc1358eec858b04f43b28335024e1aa416d8c5d265217f430486030cbe1d9419a80291222557c36c882110521ad40a183e9034e0b1420f80150882493cb6b97c92cc2256a162c3e905b6321c27782c5065a04cc26c852b1ab1321e014852f0ce2321cb6b8c4b3009321e22e8514834f0b6c08781070bd25a24bd1924f2e5613f468581a708ce187a62ec335005224443b288919122198a4adcb3d16662d045318b2f08ea0d9cb3348918c7218ec353895a87235d441c845699a0e15a21c8d3db0dbd0cd61c8802912220cd4643889081bf037c07088c891231d841be83e3180e2244331956b0d3e1b7a45ec8912ad61a7c45e4391866a00a44888c5d072133065eb966517d132262ac986c990f0cd41f08029122231741bf8029122206240e781bd0256060496f874e98bb0fe435d88d72b9a2244388869f0dbe34f219ad5d702720cd25adcbd72ba62fa2295c8150a552d265f68bd715be25745f34335866a2d2462e860325490cd60148911066a57cc5ad92df181a317432f86030bfa159c42391e298bb1d9401489110cc618e431d8d24866b1d941f683e9066a301cab44b5b96b6545c5a481652a2a17343b286d4980f1d9432f86cb15192e4e6f0866296b72d24b44810b005224443b28b5b0cbe1b2c5468db096b7198c9609830969300a44888afe968702d40184aff8eca1824577c66315db18ec6a84acf8eae1c1c9ff94b294830bfc181837e93ff61f42708c8c93934b7400f8c869363089c08848fba17209bc8b8488583e602e421548679b1e2bbc1e58af2906b02d427e47ef8a6214fc56747c9877a2bba3e1d8a9088511d629e84748e3f0ec41e48aec8e2736947cd470b87f210ac0188205024a0d6a156d7e1055a3e441538f6a855b0ab415990248ce3516c2ad45f98296231a2f9c08d08ad16ee18496368b6b2dcc5bb45af972629cc2848b9c89fb15b466f437787da0fa417c837689372e5429c8ad088e34b7400a847113b111d62a18ad088e359dc9e042c592c64f02158c0451a5d0a7e12682c4845b18fcc054115924a2a32058c3f7040900a601480b105b61d9433197090c7618e408581152cf2193407982b1045a09846f58475093609d40b38470845b00a432680b1022a0b6cb3c810b0eca198c31d97090562) (ReplayFast.packedGroup 6 0x202233cadf17da2fa4b618bd6887f331c11189d913ce4b721ddd0c920b209b478f43af887e2f721c2c393060d0ca605a846685b71c047a44179818e0324018415787260ca4440413782f229f2095c3ed13de0f9206ed489134502361b8836514f1020623685e52d7900a60148081075a02345998157025617e45a083bb07f2244409b80dd165a066cb90412b805202345998081075a298c0958b4107760234014812b16822ccc16d8b2b0102155cadb8b3d166e0e1459683af06da2cc495c93250be61fea1c2c029011a2ccc0958b410aae2cf43ae821302ae0fe404083ad12220e14202835d1a021aec46b4385811a00a40958b411666084c0ab88030ff61f3c4b38385029a2ce41bc96a8825700a40468b33025602020abc029011a11c4046802901022ccc0ab85f916820eb41dd808d0052020459981570bf22d0459782db16560eb4adb8b37026e2cb41d7835f16624ae44d0880309a62cea2fcc3c7079a2cb409b8ac482af023401481570bf24e2c5a045f9805202345998081079a5ccc5624157811a00a45978a6302962ccc1b3821301020eb459e92b910061fec3e78157070a0eee56283b316621bbc1e285f916590e1601482db011a2cac04095b7166e508c6d08285070a5c920abc029011a2ccc0408b4102570f1c1e68b2d02862b12046d45b01190376111815713ea1d3c083812a811b00a404680dd027a2ec45eb80290102244430483bb15ba0f4c45e8be08c731bbc57b45f98d5a364a2f9c2852f4d10ee217894c85070eccab2408d81020eb40148911011a0a0c49386a11b250a0e06e808100520eec070813d05050eee09c80dc811b02041d6808d0d4260ec39e8d92811b03740408029011a04e40c14283977a07fe1e68ad6811b037404083ad05b600a404684552dde59e4764828328860df409c843f077615c44d086711ea10376a2d802901ba17cc5eb40dd81ba198404083ad005224442f981ff0c7217e41d685fd124e364c21d86c70a922bda31cc37106d6180c2fe80d514ed17e60ff95b701ba02041d685f30cbe00a448889271b261b442ae96d71bd907fe2f980810052060c06e8081075a00a448881ff06e20dac1b283b514ee29e43cd8cf683ff17cc06e802917d2198432f8081005224440ff95d30a7a2fb20ffc9a30d722fb454681fe8be7182406e45e589622a02236c53d1515037606e8d2e876b2a2c1da8a7a887f5b6460142c5876a2f42145c21f020e020c0448cbc85075fec3db88fc850301743d141ff876a2f320bcca8b079a296a06ec17901ba00a4a2d8be882f305e443786a906fe0766272928683072fb41e68ade82f303741ae802917ae29fc5f292b90ffe1e5c01240e1878e0f1457540dd83fe1d94014891105b603740708e2308aa0a0422b40e181ba0764014891105b6031422a84572cf21d94c2081652582198cab585e5088618e44c985cd06a6019c33a835a81bb00a448880dd03060ac4a448a0481bb041c087806d0abe07641ae8081075a0b6c01480c502f2493c0708a7d174e2f6c5ec821507ea053406e94b70f2a1f3c3bc8df3284606341c2824d050a08145e58bc106920e8a0bcc0830eca335433140e180da0204014875d30f605e407042818866173450283790d8907660ec81ff805255f45ee808130f6300c1e383cd1772050c57341d985b6076422a9679288615c47a8845709ce55aa0ecc7650052076453e850917b661f40c186b903fd07660ec86b910de060c0ffc2b103fd060e3b2844d085a060c33141d9810200a4c3d80e10a122ff41e383cd176e050c57140e195160f1c1e68a770286296a040c0e10052217469780810052038442e408183b20d741be837b0052038459a80e10052516c59e87650be6020459c815913fd020601480e116662cb459788070ffe1f843fd875d0abe1d9416d8b2b07ea0204ba186b3166261ec4d08b4116761b8c42d862d0cc5076601480e1166a03840148b3306ba298c10983fd0ff61f3c4b381d9010203cc1408f21238a432cbe8905a850300a4070957d0eca0764488966108aa10cc6a8866283b300a4070828103b200a40708b330102244416d8a630eca0b14141865f27ae180c30485fd2d1245b41b38b2f0d76202c35f89230c3201144ad4283805203845998a6303b224443b282c505060db44488b2c850701b42fc8c55165d076601480e1050211b401480e103b20a060468b3483b303840148b3501c200a4599835d14c6084c1fe87fb0f9e259c3ff8797021e01b448882db2afa020c044828103b20de41414281967a298c59c966127990766531835d16660dfc59785f90e365982070c1d9010200a448882db0eca0a2c32f8281087e088c14d863b0a2a4ca49e786bb267e005400f802101c22a3444081371b6d10fe1458609005210fc31d45158a2a09dc13890028c770a0414585fd0c06197c3b281d9010200a448882db22d640f4786917304da42e499496791016493c4e4847322d11456768826b1dd10a0601482db00da0a2c2f886090a2a516c9eb882d0501145614595170a2918ae8e08fb5092646b228ac28b0c12042c0ec802917ae29fc1b8982a887f2f5c1b88a7e85170764040828b053f0a7c21f905f04ee3c9221fc27904fa3b4214fd171207a09ec786428b83b21d9404082db05164f5435b86dc85170a2c81e900304e6417a145c8fb04f2)) (q (ReplayFast.packedGroup 6 0x294416888b50bde334a2a8c0810da20b9c08385510c8e0b622a8c2e70112020c08781070aa21d241bf45518d520202140c6d10d92113402285cd011e0a0434c867514ad0a06047805d26721d2c368823f116e346c16c861b050105ee919869b02f5146668282d888cb0a5cb9a88f482f72c6c8fa848d1f8d0206040823f15fe05ea0d0c74b11e905ee173808182460d740148107021e020c0448081075a167c28c837f2afa05ec33182df295a0684102834d06920b6447a84650e7e608c1f283e30aa261b2232cd590602119439f8d788cc702dc45a870a86030eac1808b428be7198c66445cf8d7243d43af88db08a506860d083288b3f02041d68089020e042c014835d0a320dfcabe817b05be167c35d810b2b9a112c8f1459f82560f9462a888482f701b411982370036246c4608cbb02f6413446345198666020215fd0891fd20adc91442998c4e0afa040c0890106043c08380bd01020a641bf86bb179a167c102842b016e041c040810b024612a428c88f709d234122cfc1f306b60b3494793d48a33041c0878299138113ee15c88fe87d723541f582b705724162269cddd20690a660878107010202240418123005202f42638031016608141bc888708c60b7c14c96e509c6262c2264081817a0224041810f020e042c014812305be52b4040893d098e00c405c84d306fe1d242f988f508c9134e0a1808085773d844f440818102173a0bac8a323c5020605e808111b633c2040c1230216041c0878083011200a416f837902ea02f42638031295a020435c807f296a07ccc1341758b3e4cd447a40818246042c083810f01060224abe971906f202f4263803100520b7ca56835d00da346427e82bb113e068c44a808123be478ca8b841b2d9a270c30f8d610ea226340ba87970ffe10145ee84d30a310b968f7831b228d0aee05e8379098e20d4018428b97520b9a091c12309f61b3c224828b27a20b9a145c23f0d9e2bbc17241238562017c0858107021e022461c837f0516058c94382bb040a048c5f9428b98720dfc0448107021613ec224805f196a32f46438c3f087a346c145842b0e220d345e94cbd89d623da65ac1071872043c4e04c8780520b7a61cc6a909f71124ab582e70892270cb6684fb06fe34f4ab582b10216041c04482df1156321c145834d187210aa643c4fb0b9f043c08389c089f71124ab582e706f2493422496cd056255ac083810f01120b7c16c84492d9a10f41bc89c30b9e017c2638031053202cc49284fd040a10cc27d835306561a0228cc21526de14625e9c02905be0f94095829502c62f4c16c4b13ad2e2c4a397c42d0e5e345a62ac295085530fe324976498730b6405b91e2985b50f42554bf3806202d48f14bd3b05e5d925e6c349024236bc1024baf80522ea69e882dc857f030c15f4ba7895235e432095fc819f010443580ce8e171aec3854ba381a662a49ee4529929214a20e6c0d31a32355a0e0c1cd038208123bac7752cf12c1e2588bf28e9f00c4090c1210e9d26465e98b072fd91d26119834d13211cee3a4873b0db91b561bf87670d761b525c9ca6706be29a25aec36f16b92db62848bfa96cb311454d8509187d2d6e6178a930a1230b259ccbb114ee0dc459640b1824a0484058830696572c2c2354b2186de0dac53e4b1d86de0dac1b08a9e8c2b185430c8566962741a449d8f688daf1d7c36b4b0b8c2a348a584c6150c8a3492423d74f108d148629084bf097a289a56dd68114c52b5e18c8323206928263ee85bd1ad122465aa8b4f096e2d5a403c8071412224460e4ac79a7a0dfa388c71113852ab64058d3a951b0f541e48c2894af5a1c1bf4a518c36185c68d49c993922052527ccab149e2944bbc84b11969281629f8b1293ff0374046418383062f5a4fad4ad1a09211e423845293df5d3c28d845291bf1aec46f408d811a321a4f3ca8906e22cfa4e8c59f0b2e182a4e6ccab19160dc49ee49c9a95a49ba046c08d17820da453e49c38e7a1ccc36a49b7924a1a024d6cb0b161d25be822857120950a0611f808f05020d4a2bed6a31b465a8c4b7857c93432404256498d980230145448bfb131a38ca4c9cbb9176e142453b498d8ade2c824b3c7651519228600f89d080f754bc03d42258a120892259c4b31141256e18c89ac81ef12dc07b44978552125a38fc6272ce11af635e8ada81c3363c07046bd87861c7a1c2c67d070915a622486bc82bb05746b644d7849615a2117c3cb09ad064e11781929247084c6e1490d841e30e23c4c53f0f1123f613a8a5691ef02f447b48dfae16237a33fd29104be19fa435c01725991e8e43591f31fe6121c90f47798f461de22f2c029047e179247dc0af01661e1a479c017139922f61b5836f155922461b88a9286af0d5cb85842a8f471e8c241848922fd21be67a903e900f28245a647b7ae16248a3d1d19522f2123c8c845038cee140a3caccd712aa557a3bcd1a522fa12148c8474f824a0812397c3290c3d1c6e2fe8765105226da362c0bd11c11afe3b286d68cf719ec5b283cd07662db233dcad3158e2b22338ca410749198e2a18b1c88031d5c200463ba87605f22fcc7572b4a223a2f9c21f0a9e075a2f2c6df1b01155e4938d9289a714f429f8b0888e30f1c5a0446d924e159a0ffcbbd03fe2ec21dacbd5175d038607096ff17c1020653e8a87076a) (q (ReplayFast.packedGroup 6 0x44e0b58113057b61cc30486bb28a23b22089c11302d623fc11c811300360a6c0b5827f85ba180430386970d42078c45b81f10aba413c80c86f7055e0f9481e411385ce08e4828811305ba038c13f936d20963b3c27484c9007240fa13fc2390db617c46b78aa915820f0cacb87ff0ffa1efc3e5827f04960b6414286270579044e0b582390a4e3b3c038811320a21324339875f118d19ce36d955f1ade20844058672899313a426f903f208e170cb168667101a217c34486fd099119ce11c8cdb205e19cc22284e32082411c27994fb3156142a339c239208a412c241903e8227142482881130ebe41142b8904b09d2137c81f90470b8658b4333880d10be1a24264c3d10ce5044e828955f1ade2084405896f09d2137c81f90472c5a199c404882729f613248178113155d23fe27684568a4f08e429388fe928b038c16e48ff8d42231ea5d904e8a4f08e429384eb2095149e11c936c82d7149c59a85271766149c0b588c7005232fc789836f14fd231e0b585270d36040c62e8a03254105ae29389a30d7205ac53f88c70eca2582463c36f17d214bc5f58bd7097a491244fc4bf24891e6613b90848e7755fc17345eb87864d12293c8070a4e05ac29785eb1706574c5b746df895e202c66d45eba092040c78992a118ba08e42f18a930c1601cc0148a388a4f05ac29785271b5229ac5c186b9042a535c5c38ce70bd61b6c36c85f10eca2dbc36f8b848a4f05ac29785eb0db617c42938a9316b630bc35c82150db21d943af8c1d309e30c461986df8c4a4dfc39484008a4f08e42938ab30dbe00a450784bf20891b7e11c86cf1569149e2f586db04723b3caaf882102d601cc29380290e82291c35c85091485149e11c8527195a1b3e313904e8a4f08e428486db05ba149c35c86d90ebe613c339ce632079149e2f88ca30a4e0f0c461903d1932074ca568c5929f917ae275816a8b9b0e3c78b45bba50e493427f85010bd65a7a2a4c8ff209105ae2e68683100e05ac59a8be91766152498a8c5d13461a845f68bd730a2565414f889f17cd15262e6816b166a0a6c5f48945100e17242a480290bfa32fc78a86970d421b7c5f6855d0a6625245f345498b9a17240b58b35100e182c2f192a1135a268a175cf1504da43020b5c8070b9a15242dd864d00521d940b58f13209231748cf8a6b0b7a5b2439d88fd05860b720b5d57f0d721ac498a8d5f0eca202c0148da916b63b2411c824b0a4e3b3c175867307860ff4039816b0ffe5ad451f45bb8a92201c2dd86ce8e774c546af86dd10161ae45af8b7f2eaa1e64a6145bb8a924c5440385cd0d0616ec6d48b4d17062e1435c8b29170e2dbc3129595121a2e04b138aca8b77152498a85cd1d921cec11c8b5b0d722ca434b815d05ce0b7445a984f05a60a7c09581630b751cee2a485cd1d92201c341904b118e2acc55a857105d61d7c5538ab725724ffc11742eb95261cec98a8d5f0dba19bc4058aad09ae1ae45508263249a008455882cd20825d84279902f208e0bac26c8d591545231e2e688071d9e1a0c0b788c7195a30bc63f83c30eb65a0c20248c7900e25ba2a4c8070b9a1b34363898d138200a42fe823f118e36a45a68b8303c605742a495ab16ce4a445af82eb227615c489b48c78052231c11c8a93185e28e40398f150ae23c42463c029118d27064c686cd0b92182c2f189c10536239c3a3850713b62ad431286a1156d276e2f09041135a13944ed89ed208d26b62f089ac93b7142465186250d42276a283c507056e0aac15a826d126e428c42990b88a0f3b3c44a8507056e214c75b49c18b92182c2f0898d1b5226b62728462931b17240629049152a157447fd1a1056e0aac15a8fa72202214c8b648e78b92182c2f197fe91ab189432b48c79d9e412c8228571156601cc52348a3906a1b6244fd62707d90d8e1b1836f06c229e21b1ca6306c62cba3c9c7931db522567678f0d056a3c62092c1250751221e1b48bac910b3d3c79082b51db520d63b282e68ef3412c8b782b523491c46824916d0646468a367cc5d2f6d1b26090830a8d372ce45908ada8b9b173436d9283100e1de22e6c6db0b9a198e2e592a48bdf3e6c81e82b722e51736403982a89f7189cb2943a58dee0e92040c08108cf0fec16ecc8705b90e8699084aa85670acc7fc40818102025c014810f020e5e8cb44981907421aec1bc84670d421d7cae683f3113a13ec0b194891bc6323227dc4d92a2e13bc2ac89c088cf0e841bc8081012e043c08397a32d126064233812b03e616ca233c0811a72020404b802905be0e841bc86bb2afa043c083810b2f465a24c0c84672a2e011432380312b8e15b4b4382d9073655ba233c5cd01ba1e8a1d0c37f06660204bd18097020e043c01482df08ce0dfc87a88e90ebe1aa4b4498190b66572416c889d074233c2233c37f0666020469c837f0102025cabe802905be042c07997a32d1260641ae94ad0bde545c02286470062571c02d807f08ce13ec1f58c792e5227940a189ad07926074c0f96948bdf02041bf809700520b7cabe810b2d1260642e685ef0d72010cb7545ef86ba119e4d1814308cd17364fa82ba8aa33ee48e742818dde34f2091c4bd0a7a32c2040c12301021544014828105b9167ea2b85471b3913ee51d84fb11cd154616f808102461b4422685cd0d9e1b2416180d70aa2) (ReplayFast.packedGroup 6 0x50614d816b0c02182430385f101321a6c0b886c70d9a07740a08bb912722eec5d8869703c6230c5858bb505c60b9a0eec29b0d2a2444127414183ba05c434180990d360a6c0b586010c12181c2f88141118a2a2453e8a8b2b2a230c5428a81129260bc2ae414183ba05c40a080990d3605ac30086090c0e0a6c34b82bd0ef6244417382dd03c607c407188f4857b142434185f106de2ff45ed894b2b2a230c5fb83a917dd07760b886c701320a6c0b586010c0e253c0ee827f8d2a093e1a2856483bb02640b5869b150e05040b88c030c122f741098bc71802253c30081e303ba13c43ef827f0dee2f420b8c0990d3605ac30485f11ade05c44c98bb917762ec446182e719722ed20b8cd6f0282026434d829b02d6180430486070be205c44628a87151229f453c821b2f2e230c3ff87fb15021f843e7824f0f2a159435886b9256e2a0c53a9743298603bc53d824b052e0b62127c60915121a6c53e824f150d05c6410814101321a6c0b586010c12181c0b8875f0db21ad435c890b06de09fc28484bd17b625646448ae284ff2f745e38bf904265e5c3ff87e12e861044a61948317a22eac12582e908c905c60a080990d3605ac30482bd06de05c4284827e857b1824300882111560b9c6b7829b0c0e1dec0ae82dd01c60b6415e8353099e07ac0b084c98bb204420b8c60902e2300215ec5a7052e0c24529427f842a2f145fe8bdb03b221e20b8c6010c122f745e382132f2e1ffc3f0817103bb300c5fc877b0c465ffa0b8d4c3049605c20a0c0990d360a6c0b586010c12181c2f886bb03ba09fc0a086830d9a149c34b86a118122c2c15e8a87151229f4545959511862a1454083a9929224042ae42bd83ba0b9c1b782e305790dbe5b68c00857b0af42848bdb11862fba171c9010afd0af66018bdd04260f1c15e872929764dfa15ed4bb0bf109fe4c98bb917762ec4c0888c3176905060ee829b02d6181c30086bb1ade159404c869b0c1205045438a8914fa093e545821b2f2e07664018851130d05060ee829b02d6181c30086bb1ade159404c860905ce0504600850917f6093c395414182d6182404c81dd05ce0504284829b0c0e180435d8d6f0aca0764b54827f2ffd076634d82dd0536181c30086bb1ade159407181d9049e09fe3118bfc849f038c6b788210c0e058c9489489250e51cc0958d1725520a5c39783a883b3413c8d48323063645cc0ec913c828305ac30482e703ba0a6c0b586070c021aec6b785650c1202640a04171a9765ffa0a0c2dd18062f741e3869b01c652ec8b983ed0256073c8dc411385c600ba04cc16b057a044c04c86db1abe4c5476482e705ba22d4169814102e22a441b28a8f1a7a2a741e5829f047358dc0ecc351025505c61b88369184a304428481d918410506089809905ce3b2498a8d5f04720dac1b0836f153e2aac69e88bd07a218940a04099822605ac2f8829b02e21a0c04c824f15322a6c548875b04361a8454e88750796100cbc487fd0e52569a127c37106d2309460885090a4e308204cc171053605ac089823906d60d841b7809915561a8445e83d10c4a5ffc830934b09920f920b8c5f1022605ac4108d6f049e05c454c8a9b15220d9410d8a8f1a7a2a7443a83cb080613dcbc4417186e20da40b88c25184e30442848d3d184230a4c0894730c4a307c6118652849f35bc11c811306d60dbc1b08821153e34f445e83d11556189417388211ade5ffc69e8141a0c20b7445a83ed07ca58dc071821f0336163a089c16b057a093c0a08683022609fc54d8a91045e1a8454e422fa5721ff443883cb045e15c4a5c427f82821a840a0816b11fe093c284821502820a6c089816b0be2181c30086890a4e1decbff801b05ba09fc283855d0d2e22da293c60703ba5aa439592911ad64a1c33f95ab0c86132637b855c849f0504089816b153230943508c47115a1ffc3fe87e110e2093c62288b330e6182461e86b10d763b240a693eb18290d1645b82dc849f1d6c3418c470c4a0f2c38687070a5e1ca437186e5131e310c60c85f129b2054627084568283132411e822b02d61b6c30086090c0e35bc410811302821bf43af8d3d0db21ac435c8b65068a2a6446688cb15222a3c54b87952572054412743458ebe1b6435c86b1104235bc69e86fd0456149c284897b12fa30846098c09068a4ae2293c75f0db21ac44108d6f1a7a1bf411589811306309460a879504265e5c1a2c14b049f18343ff87e1068a0d0c136824f1e361a4c3348592828305ac36d86090be2044c0a08a9915362a4454e8875043619cc95c44f78a4e20020a0c16b0db6182417382dd01c6208445584c902d61b6c30485f12abe35bc08984f7042a1424344815d02823c6444a82b707da04ac75b816102f1050616e88ab0c0209b4367877b02825ffc15a90b88ef74934b4f807e8283038c1f683e502560504b4f8389052a0b62367c15d05ba038c30496a902c65b8c94888b502560c2c1d494af08b64f02344cb651842310495c86250ce70f2c400937f0a4f21dc39488d50ae2501227bc5f1184a31146238213115a18941e587ff26fe20c439687290c66501461b852f30d235e461e8421088a05343bd84f689931b6c0b586090226414426486d90d721b3c5b244c98c121d7c2648875209d13267678071118e41142b8904b09d2137c81f97dd208d)))) (q (q (ReplayFast.packedGroup 6 0xea60a08b8286c716bc4748acc82d7289c5058627042a142432b8a2310f61ae4428881f130e28a20a0c59b02d6181c1b18445081e0ea40158509028224c45c8841d068a118c03f89471716136c8dc92e7298e2e5a207c141144d0d8e0b5802b06c60ea60a08a7086c7113c187850906c62e4435c842d103e4f74b29919486c7189c25e917f19de4112171c4c50a7505ae2cd8b9b125600ac512862705c611140b58345937635e2171c02b061e45fc67786a91ade4114437814502862e8a15ec4b1146109fe5438073146508e68c98f1104f64112117c32322d505be082845a82d74bb48ca41418c4e12f48ca40a5a62a357c36e880b0d6e2494b4f829711e900ae015816b013323fc36d402b813205ac2f886070c1218040528141018a00ac0b78b55122a29945ab8215045e1b1c11c85650c5a24844489598847317c43038609045e2d5c5328915018a18045ac86250aa62d3c5a5982f081e15744a48b52845f2d5c4108d6f168e2d2c69e8b59079612f4bc8416f8056050406280a502d61804304860701320ab435d970b045e09fc11c868306da05bc5bc8b7b07a21894391422f813200ac1568141014a05ac30488211ade34f411742ad96ba2e4a117c22f047329bc5348a730a7a17aa117c36d16f22dec312922e82df2e6c5ce83d10c4a471c84b831322be56f463e85cc80570504052816b0c1202647899049006e00ac824822f2346171412387b110be05bc37e869282df2d5c5ac8625234100ae824816f0d9a1d7c38884af07ca0fb41c781cf005505be824816f045f412406285492342157415b82ab1f4e44040efc0ab02e30b44ba2416f818a20846b786de828302940b58609013205040b78b5514ca2d1c284817316a26044a448891088a3b646778f2c82df18242f8816f02e229bc5388a69078652a440088770d4229cc25e88d482e32d741b683f90a4e16d20b7c609104235bc0b78a6f14e229a41af83c3043652a453388031a7a21444c38a7282df18245ae817306da16d45bc8b77302252245b88445096e3cb47a488af1db10506052816b0c1202640a0816f16ae1a845ac8625209e33bc276917e82df0504350816f02821a0c052816b0c1202640b88a7114d208bc539417182de050436686c70d0605ac30086090c0e0264284817112622de45cf8b9103c656545cb8949293607cc0fe8b0b27d105c60b781410d0602942f8809902d6077c0b88b7b11862e3449982150c0e241411c41df8b6a08bc2d741718c4a13ac8d28571232905be0a08683014a05ac30485f1013229bc5cd8b7702de1a845ce416f84260f0c3128acf0e524dfa0a0c0a502d618242f88099028229bc5388a692572200443b82ac828335bc0b586090be202640a08b5516ae2d2c28488c316a261e45a74141aabe35bc41080a502d6180430486070be202640a0875f1a7a1b640b886b50d7205bc2da83c307fa200443b81df0a122e44156c627097a195a0efc3fd100221dc3ff87e117362d845c786270966530c9bf86571712092c31a85210afe2d14072934305b105066b780a502d6182404c8141042a14241568b79173e2e440ef93dd2da9077e30481de855b35bc41085f1047216d45bd83d10c4a61e45b884b70ca64c642a08b752c4e2b2211cc609111617c41e188c302a216bc5c681df99720b9a0a8d2b9100221dc3fe88710c4a23549bf857128dd05062f88929125a2ddc5cd8b9d0786084cbcb86250ffe1ff49bf883110e21cb439486330c6218bc31a890f08022e245a286870d0a14bca5687a70842111441c84ef098a077a052c69b01322cf4531816b0c122cfc0528f13209205043508609167e2d0431191a082832cb48d18b330b8a0c8c3ac84a31246014443140a58132298c0b58b2d2cc22ccc35c94d716822cf410a8609167e0764a59409982d602640528c5d1d921a6c00d81f10db64c546af86bb1a7a0b74c39825d059a0b4c1738239055a0434355845508ae05e427096310ee9029604c816b014a05040a881f08537421413b8f4083e32c740f88a9106ca2a3a0f8c37106d230420a8c6bb013202940b58141049e08cc30086090c0e031417388b5269605442b2855d0dee375c1f28deb04ee077681282af20b505466b788211a7a093c11982dd116a09741698239055a043435581792e1d050630492a12092050499482cd0b4505068248141269603142a4855c828320846b78d3d05ba0b9c45a82d3220208e4153916c814b07c40ee81f102d6180430486070132031478992a1209208cc125924d24964ca4b4f877b045600dc16a82cd05a6460c02680210586440420481410d8e1b342ae97610cde25240f1913909b22c2c8cc9189022e02920a0d1a320920314173814102a21d7c55784af14ee2eec5d88bad176e0854b3a979682a304ac0a8414197ba30043ad814083e305ac04c869b03e1093e295879283e3182495081f10d765c2c3008607018a4d2c2ae85650dee0f941da916c83e320846b78d3d05ba0b9c45a82d304721c445dc8151a3461c448b68bb1177a1c0cae9414197722a1c5ee8bf9064618da04cc16b02823b24a2881410db602646af93150d3605ac35d8d3d03e2054494341f1b0e6264c0f8829b151229f41278a8a853714241b78bdb17fa093e25e939883e3300446392f3234e09ec78c41dd86c6221c53b41719d9e3c6c18d8cdb1e09) (q (ReplayFast.packedGroup 6 0x6ec23444af84ba0d4441f88de88d35cec9254465805e00ac354823d104235bc12984218bc622d40e789632e7611a469e8266805f0504038802f057622d4197d7ff0a2a12bc15c8eb104e23d62129c2dd05ce038c16c402f828200ac0178d6f0bba1724197869904a608d430b835284a717743a288d105aa5c54994402f828200ac129802f0d462694473402f828201c403b8465005e22d4bff84af08420e3c990965a884305040388421005500be01782771625094e015814100ee01c423284670c02094c11a84b30aba186c35344b3865a108618788b52ffe12bc210827121763ffc7789014895f09ac13b82b71d651046704848d090a09ac7bc4253805e09dc354802f061e0cb412942fb889e4934034935d05f611840184253895e094cbef8669132e1042257cf73132a40b2232c5cb254a111423288b509d2116a232c02f1f1e05cc55d8d79295a0b8222dd7c50ae2116c76e826b1ddd116e13b8271201d0dd60e7804708d20fa40f9811b11520dd2210ced31d623b8cc038ecc88233dcc7b18ef11eb9102e354802a85d735bc16e82e7020a0b62130c6170c361572038c0712b9600aa0b5c26104da37da038c07100ee0504015816b08221aa4207804705c602f4233833b023a0bac0558031084227442bb840b2ffd1086233804712c659544fd8067089d0bae17182eb081637a482742eb867635bc300811d081e011c1758963038e0b74173837501c6163a208c4e90ef215c48ca916b056a4112207cdc50bde371c82742e399e21cf440f416b85c605ac11ec1cf008e4c5a0b5c16b00560ce411e42e382d600ac19c832d00e205041878d97116a5ffc49b85b1056e3b3c828902f006a19a420582e3258633ca205cab50c4a2ada0b5c02b067235bc410832d02821bf41f083dd30da207c69e86b909be102c023816a88170c3c6cb88b526425ffc49b82b71d9e41448179043208e400401a84190462102c04f811700a61dc21abccb305cd073608882e6832b087c0884071805601c4ae54151acf2113a038c02b0d5206540a881cd028200ac4d28070832b05440e68077028200ac3008d6f08ce05140a1813300e2065419d83571b890dd616e874b2cfe0b621abd31705d702f46cb80d112c60b74470810d19660b642c7969e832b0cb40a18607104208f411a82dd07d2065414b84df136e262a0cac8b5032908f64108d9712c611a20a8c821039a01dc0a0846700560544175833b0c02050c274823d0ef20be42b889b522d505462e585f10a12085430585e10e8e138c3a8846318f632940a88ca285d700ac196804b039a180417186bb05de0d5cb8a81f302860fa414a814885c7180403b8141005608f60a184e9032a4ca4133973b059a365a0e6c02b103e1d7c351873d0d721aec9a4871703a6051444e84e902d6365ca1e9176832b5f242b882eb209505ae23380d1021a073206ac0471acd01de01595cb01aa2acc01586a91ade01dc0ca80d5158618042878837101a2b0431281410056050c099814514be5ffc384816b2cfe0cf411e8277214260cc836423b87aa1d4c31280c30a8605f43cf87a110ee225ca37865482d7111427484ad1956150c9124077832a03545618ac10c4a050401586a915663c64287883b106e1e14406816b088a413c8c29195047601542608076832b00ac40f80d515821cf4351986d19e214bc1d683e107ba297c5528aa9031e1d6c28b40d5828200ac06a82e3032a0dc464986a9032a0dc41b48c9502e61894207823d9eae3b84798823b047a0dd20caccad0d52103c1b180719e32413c038823d0329103e2e5860b0bc65ffc1b1c625195d0b8e3548821061e1bf440f8c770d6e182c2e5986d09be32b43138c4b1b7d0356015814105c6035435494bb06c613c42858837101a324c1b8840e81ab0b8c300860700561aa4410814118ee316c1b4986d01aa14bc2ac83ad07ba2c946398c932e32621cb6f42e382820b8c63b841106e20da4626441180561aa441082e30c4e104220cc6930b121a32208c6fd0d520c3cc3691a909be13a48cd917f0406413a171c02b0d520504a5d836309e2142c41b880d081e0dc41b48c95189a050ca399287160a0b8c648440f82d6100e22283a989c6118a1b1d4bb0c021aa46b7836306e205cc1b48f570266051477097ff047608f438483751e6211142568c8b1e8d0dd618792c30832238c333880d1e123d2c42f832d09be1a4cb258f2686c752ec78c80710286231c11e8195088a138c27491852336469427985f2832b46a4187917f02d64b0c40686690cce217c89e919b0d260cb426f91730e061de20b5cf19235260cc8bf41418056572c0158141075205ac538850917221ae440f8b9f16c62de4b278dfd28e64a442018b6b18de2e5c17487fb032a4aba0b5c5f1075200ac0b586fd103e1ae431384bd0cae21ec43e8851100a0d8c5b9963d11d229621b1c4bd042a1424c51853f06c505ae31385f107520504015830f02d603cc2078a73097a23547a3887d00fa20143c084030fce0dd2207c173097a3d1a0b5c627097a3d1c0b5817318d614f453943a98056572c5c185f1028229bc0b98b9b0c4e0ea45cd8627144a14840608e470cad0ea65378173125600ac1878f4727ba0d142228f3119de3b820a0c02b2b9600ac2f88141075229ac10a8da9170a1ae43ac881f170e2dbc0a8c3cb02a1) (ReplayFast.packedGroup 6 0x103a075c5e11a9103563ac85d6818b35bc2e4971c81330cb4ad0401d813200ac233930d003a178c21f80dc80d70f8c1f682970f290076015846705ba007400f8155114a03ac2b5806b08260b9c222865f0a31007601582dd08ce1824173932b0446038c00e91b90bb2094c2768d6e805f4cac0ac80e3044600bc2d5406f8bb2094a00ec02b003a05640fd82dd003601ba00ec02b05ba006c995801d03160b9c0f6865f2ffe0b64be4934108220bfa03dc7470c9501be464802f889e17842218c3f095602dc16c402b8056572c06a802f122201ec0158127018a040c2e5860b0bc61784127834500de298a081c07b005e03540ee80d5018a01ec0178911024e00ac0b083450bc2182c0818a7f166a0dc45eb416181aa01ec0178cbf02c23d3a062c07b005e244406a8127018a00ac01486610cbe32fc7a7827f0b961c6c2d38b35049e0a6c4d094ad00c24f3a14dc069155a18644b8427f805232fc7a08161890a3cba093c02f024e00a40b081dda31e3d048428277166905860178d9a824f32fc61d8f4081ab1824017891100f617c4015830f024e111406a80f3068a058459e8a63167e2cdc0db85531e8242146bb91fc82c301ec0b0829b231d058601580d5024e11140178911068a18242c5802f028b2c1c60040d5824e111401580d508ca182403d85f1005e0c3c17082c3295a051459e8b3f14320b8c59b9085243e449444680f6828b049c222860905c252b403d802f028a058414d802f0c12049c22282e1295a162c6d941619e26463c13f80732d9636ca0a2ca8715122834540875909864fd43cc918e824f0354304807b005607743d1406f85c2286417182c31e82421490f91fd21ce5e1403785c1064d0356017807b049e2cf43048b3f00560c3c17380f3097a3d04842921f2f72439a03dc02f005601ec2e580d513461ae435486d90eca182c2f083a881ab01ec017802b061e111430484032cc21aa441080d52f92119406e82dd0586038c09381112782586410f8145011a05cc13b8c77029204dc82c4145a08a465487f888d1f45049e015802f122201ec20186a9104235bcb3084450c120354be480dd05ba0d14232841d0c02172c233830f021a25ac30f890b0cca05140468421024d05168228f11232e00dca7c40dd8c120b9a06ac91101aa0d142c5836f1955035617094ad149d01ee015802f028a268c35c807b05ce207c4e880d508b627fc0468971312a058ca3992c902f63034bbf40d5805e05144d1807b13a203542f1877b01ba51cc4b892c930550356015802f0d520b7417380e31ade244416c89a33056035408695ef02c2330a0a2c07b05fa0dd4015844f249a1aec40f967905a600bc48882e72372044417796f1043e262c0a282fb2efe05ea17ec44f081601ec017891100561aa46b7845b011a18042d8835902be0bf40fd8443131649b430e825288b75aa4046440b80f600bc015830f089e102c67d9661085a06dc82290c322f1102ec158375805601ec0eec44f249a1aec40f967904ca119423386a910420b9c086804706ea049e257833a81ab02ac06a407b805e00ac3308609024e268a017c02b2b96116c017802b00f611940ee84f11e2d01ee23485cb08b600bc015824f00f61aa46b7840b0c16178417380f313ca3752205c02b005e11a403d8f17046a093c22d84451baa0b8c1a293dc85c70b84a56857c80f711a4941840b1ade00bc234824f00f6116c222825308d2012401580ab05c60f8406942e388d2012422d802f2caa2724baf850680f711a422d802f00560b7417181dd09d201ec2558506849f093c9504469805e00ac234846509ee1b6c19c81dc89ef11a4232802f1e2e00bc015846908ca116c0ee84f18d5210864108d6f084111a6015802f08b611a418784f688d300ac017845b0a2a11a412784f11e9e13ec79744f1861e13c483591f321b20aacbdc911501e635f2278c24f061e13c42e384fb21e65eec0798517839e034227dc3ad0c4e123cbe544698a2a11a444282e3049e0c3c27d82e721e6425c07988e488d311a48354515861e46848bd92ab217e3c4c82482b522da5ee424780f32cd64672287c0c30182284a283c4fb27ba487a27bc2e701e6141c27b82b70b823b04bdd8f7e8a0f41ac84b84931ed513de7a790f311ca47ca278d097090a4212234c46923e503be32480ee89c3287c25f8b8288b700acae586090c064a9422d802f0f4507760ee8e21056a0aac88641dd83ba425a077c0ef05b112cea0d835288d30ad48d741138226365a232c2cd05b9116e014813300550bfe49b97c9091a5ffa017c02b0d5200ba099c14301a100be01786db0c121d946b788211016312c01586a9026505ae131845b052e6172099c02f0db618243b286d90d7236a435a8d6f1042202c0158029047e1c6c2fe955f05fe119419d813302860514186845b112a5ffc207927f02d511966b78821005600a411f86db0e36557c3b2880b0bfa04cc0a1814507d2116c0d0c2dd052e068222dc0291a76098cb4282971b2d0bfe36d86030c1200a417183e101a24a94c15402f881600bc36d4141859a31b203bc01f03522762038d575059a591a017c02b0d5200ac23282e3005e01c403b81411ade11a412982dd05fe074422d42ff867602f428a89b505fe0a5c4c58b0088d3119416e802b005e0cec023846705ce0434257924b13b2))) (q (ReplayFast.packedGroup 6 0x23222aac273211109f63b386dc847308e413e8f4504f23b6213ec27d04ee42222a9c9250dba1804604442f885e26822a7d1ff1e86421c26892228a9327ec4e344af8a7e12ba0abc73302ad0abe157895a860f0c1c5ea45078d82141a14fc54f053d14ee11b8cb68a7314bc0bd452d847e00a44ee452b847e00a44a94527847e00a449844318de619c20abc73f02ad03a621880e887a33afc13d8fe8879f24f40eb43b7879e1af41db8af48613005caf4417182e2114a183c3c3076e0f4463241258612049418344fb89f611421cec39d08a5148661680ee863f0c7c25f84bd1469146635e8c170f922ec2260c0c1142d0c7e51984c1180108be1178e03063e0c8482c4515a10e489c7f3886d243108be701822f208904860908304895f150c2574507886613fa282c1990171140e93684a90c8a110227dd24d288513de4d4926c89e3006c48f44ef9a22168469344d9839206f42b644d58086062404840e981d212b2172c2e520d113261fb830487330f9c1fb839889734a541214399840a0e6422944b389de5dc426c42ad838e0ab2257c5391995126e37b83a688e348ec26084bd148d11a691c84bd1939116eaad8d20873f0d241a5839f03ee0812221cc8119620f3458840e981d2261221fcf4904da43ba21ec22301be044221bc7ef09350f56b1685c326cd072e1ea9140837f072c0df8204884341a486b826d1e5910762e292950491101e203840d23c90e7e102839f0d91104e215835a882309ec78f440388065e5a205c32b2b1d100e9c7865687e300f47b443d595ae5d9a058c0b106110ebea56924d01dd0e7630d839d0cda208a1d5c3af075632541ea8b0487570f2c1e48b26875302bc4d943758af612ca1b7c83f27c90d6608e888085fb0d6417e8a5c86b30f2463141839602060a1a2c765175d0cbe5bb83c717390a6e14d8b2d08e22cca193c757086d0bfe6018c95076231d217ec3cb14c105561ce815485f72cf41928b3285df1d542eb42eb8eca00a411f896711010b8ea878dd92bdd0a6e14d8b7b07862d62160cc5713950ab609881bb001600c214fc4d52c490a6e1e883cb169509fe59997911679093ea99970e849716c40c541f18a0a0d4c2ef850283bb1aa40c5c1f1055a2d1a0b5ca211a062892035c7c5246d0076035816b03ba0072081d24d04be058c3e1842a80ef008403b406b80d6062c17382dd020600741139415018a512405d85470aaa2d220c5c16b08ad01ae00e806b02d7062c331801d0ece05ac00e87670206244423380292dc24edc068824b011a1a6c35d91e316161c6a125c0d1305507f6240918683df00a43b4936301a1077636d84e730b5040e00e8767020605ae9d482e6820700743b38d2d003a5e0c08181dd0cc5040e00e957d298a07b40f593b7020607743b38b1505ce17f416e82c301ae119c1f683e90e361e6c454829711ea312c0b54103803a0b7416180d708ce55f49db82e701a2197c15d81030c3a478a0eec01d0ece062cabe828a8317182400e8159aafa0b9a0aac61b0df504565c28625170d044e99091e281d70b74062c0e31361029695682e680d70b74017c76927a100ae5998b2f165a0fc4598401d805604e40178d5f0db600ac035815526560b7421e801d06720f8c1f6875f0d3e029200ec02f1abe00ac035815505ba10f436d84e52dde490c11188a5262a03ac08a801d261a0e9c0898253155a49343af867b0222088c98685ab3152115405693dd0a5a0312089c11302ab0b9c075c02f1a5d035631e802931524f92037d1ff09e64862017c06f005601ac1738223005e0442062cb83170a2b2c06a8b80805f00ac037815505ce4cac0ac8223022a01ac98681dd005e031407584ac805f00ac037815505ce5bbc452924b1af65e7c01782dc82ab0554015806b0446044401581552656062c0eec1cf017a25e20c5c06f0be200740c58b7d17062e1456586330f11062e0aa802b114a4cac0ac8a3d2dde492c0c5806f089e13b4175418b82aa044e089802a82c308d4160415580de0b9a08ac1ef03fa062a037c029047e00ac233865f00de20b408a812784ba0b72037c02b003a01ac093865f0c1200a40aa806f249a12b459a8f8f143e2df425c8b8282ab00ac03581270cbe119c014823f0bfa182403781152d3e007c2b541278cbe119c014823f0c06182408181270c3a054e95291e2824f08d402380ab2a1e054c2b541138446229423384c900d707b4993401d805604e416e806b00561b6c76482cd262a357c00e8467261a044c17396ef114a490c55683ab0ebe0fa457b829e82270b740358ec9059a092c98a8d5f003a119c01487652afe202c55686b92d0a044c093406b80560b7400d801d08ce4c34035824b0bc64d2c166843f198e0b9c0c5821d022a01a412e968500fe049ca568d991f1d049e5eb8be917862f941b2967510f104563b2924b155a4cfc410879b2b7901ae015801d00de04e403541038eca17f441482c10db101be0378029018a094a037c2dd05ce3624093406b80d600ac233801d00de0b7416797f105ba0b4400d82e70eca180cbe48c3b0956187408a932080d700ac233801d00de040c468806b04460b74167813d07c604ec1ca406b85ba0b44015801b05ce180c2fe813d00d501be16e804702aa00a4452822301c60314037415585ba0b9c6c4927f024f197c16c4103865e) (q (ReplayFast.packedGroup 6 0xfee23c929d015a453a1fac48d22b50f16020967b11e6042440b43c39b0e073c0c3818106dd0e7e39a878a86d302f434241d7817a24d4678406b8b8201aa0dfc5cb140506660eb8199037d0d5648989c284fb2f740618b04849b0f141e180d8842b0e7c05841dd8b321654b0441d9805208fc33085cb088a178433b8353161613e4a948440832700a411f86cb08da259c1f24149b03e193c0a482b881ff021c17340d981fe296c04380d905cd053e275817a81ff036457480ff15ce064c5758755042a2b1456e81d9029d036656f80d90ae9064e56f88ed11b603643af8193158a202c56c83690d4203fc573986d0a5e07742b94193958a03fc57380d911da14245718adf0ebe236c35c880b08a62b641fd8d07049a2b520a7c371080903fe16e8adf2afa4d1c5748609005d03de1ae858081b32b7c4768aed15d2036407f8ae90e6e021c50a835515c212ec98280f681b3053c5748a5b01b255f450a819315c212ec108874504fa0d74316983b15d6188cbca8adc81ff296c06c80ff03262b8207fca5b158a0364abe8a1500e617c49ba8adc81ef036452d8087142a036c5738ae90eb218b407f814f0be2196c07b887b104a11fc24e414f810e191c17040ff81b2296c5628ae70eb2021c50a82190c5a628cacd92cb0be2191c56a40d995ce0fd4574814f142a130c5748215029e285406c80ff15c50fd64768aed15bd0d5631e864903262b9c3b78a15010e053c52d40d98a1203620c9c73703264ea450a41938c7a19243b7414f83ba00a45748759042a18b43a2814f15c61424b5c884f10ee196c2f8983b0bf62baa0a7c02915d203fe3ac862d0e8a17ec575983b12ee17c4572865b26fa26f206cc2150eb218b447788eb0986619c9c48849109e21543e7878f10ee196c1aa80d915aa19245709493090250e206cc5b7098608542af83f501b2224c98489b901fe014c2ea8611006a02742fb88610fb61dac0c99499029e1e921aac84f0f1e01cc96592bb15aa1924570432980da00720eec4bd097e2ba40148a1482930ad4c0f413f83a205ba03dc13f08a500b6043802d0892597c2b4843918d100b601680872a2e042c040982a805b0d74a8b810f020e042c0bd91e30292172419493d70d8e5a2c03d84ad174e1774320802d2e160d5433a8352805b043c083874d0b9200a4b8e86410d9a0d7404384fd005a154a03dc6cd0d8e021c014862103ba0fe44058b0b00f50ca68f1817b06ba021c1fd94ad13ea137419485bb040a188416180d707f6172436386cd0aba27bc16a88b71a3219d41aa41498216021ca8b91e302f60d74087810705ba0feca5689f50c420ca410294c51ade1a1c16c8f8f26ee0d4434d8d3d0676074c0a44687810e00a44e64171a92e05c2342c93519d916ee2dd940d09fd19fe04380808973171425c467b8b8a090c339c7b110be1a3ca79866722a119162478974886b10d4c3c8645120a1904338c60712a1160604b801c826b151c26681350b021cf4b62466d807648da32ac0370efd194e00c8021012503c602c80f089ab017c26a434f869e098a325c61b1afd05be043816e854301e49968d12844726441118afa837f02f445f413f8c360a82097c21f03ae04bc09f81be8bdf172c20f45df810e00a455a84bd1565162e8768f472f76422a291c52320a515fe055945e87930f24645457798fe0f24587454b97d612f45f44523a18e5eec78e451999022c44654895d196112de846922d056e3fb21decbb9176226fc5de40b3869202cc10243b9ae022f7a111c4b704460ee457c83b116050ee61de83c918bd0ede35e83b7077214620aac73902aa114a28ec7e317c111ee2ea825a887b0adc87641bf83a61b140df418f9596063c5b34411afca41a21b0d1bf219209d478f41f7816a0d840fb42739b2e162c13982790a950e861d083ae876708cc0348030873748047a3908b08f648a21b5d12d055642321b0c52308d5088e5ec8ae107662f3a0ffc36b06c22f02059c0b3073655b436440878272021a0cfd75d164905d68df841120b104ee58884bd161d021e043810b02760072070c0e103fd04ee0c08223010e04ec2f940df8aee17ba043c19f017a037c28e8223114a177c043819f017a119c64182dd087a05fc0ba41ff8afe07fa0cfc5df033e041c31bc4670f0d18660148618833f04f49e083e305ba067c16180d68a3b06242ef43298a3a0ca21dccbcb07722b72259c55b096518c646d8cec8c5f4f1416c80ef2ead18669778468838b4f040e243b7876e146221ec43d0c321896a8b861d89da1b6a30cc43d0039183623382048383119c0e0443d827210f21cac3e5072a270c4f945f98b7a16e42db90a08bdf2bcc29f8c46887b06242f780bd087a04ec0c082230be7119c6ab45ef89d204f427685ee8a4b536499082a30dea14922f7d5d707c61bbcc3645eb961e31fc1c68ca68bbf088c2ebc94502210ae615c8f6e82830aec0a08d948b1736b4bde41458b1605122d5c5ab1589067e0d1819e8b9b2e6c2dac623173916ae5a08541167905469eb81508b474a9c1a58abe850f1824ab5425184a20a1a2cdc4851d8d164e7158f308b133214257457f951a219a264c4c9155d15f60de81468ae3005401080e881f3036c07c432f865e2d5223ac4750ae22b4a257c4af16462c9c29b8b1e8aef14f42a18af08ae314fc5ce456591f6) (ReplayFast.packedGroup 6 0x1eb492f87dc83c712342448fab1f3e3e9c7d78fa90022136c7d241259b9e46540fe8fa281fb03c468540b185ba049407e80890106043cbf194eb020e00b416695cb262a02c2092c0fd0112020c08797e329d608cc083802d0b42169c2cc93d504ce335c16688330b1e333445d40fd805a572c014802d0106043c08580f1011233a409282dd116a03f41618233093e1b6c34181e309d60f3a0f1c0e11f361c4c87d903d17722ef406c888d121904960858083021e5f8c0788107011200b401482dd059a0492058c233155a1d7c0584125861e08cc36d80fd0d2e4c5409280b1906658dc2c780b0824b4c5436d869719d253ac119812504ce078c355803108c20c3c6cb861f1a1a1b241084125a62a1b6c34b86a5061e08cc12f842f024a365c108c145062107e6ae58b5881e30d740438083005a0a4423380f1054a062c87a834f03f103c6043829105ba119c1ae810f020e020c044802d04220c0416895cb0db61a5c0c5824b0e1603c4364430184220d7401680291abe094a108c08706ba00b41088029116a0d7401683012b96021c085834a8603022404382910106043c083835d0d5600c416e825f005222d408597e3005a068c2c780b9060233343528cd0869f0d743af82a5155a12940c5434b8d360f9415d42a58d762ca20fcc08708ce043c0838083011200a487a85cf04a607e4641429186ba08cc11b801b1182246c2d8891684a309443154211ab96062a052c087014907e668c83a883eb1cf439a84d7069d07c639a834b099104fe98a8d5f155903d608e8237010e27dc0e495e481e3009c00b829513c5025619e8b0c80fb171401b832104ee091a000d03b03e242dc8ad821122ca0004785805300fa3e6407a89430af101f604a8167207608448b281f1216e09bc2ea80011e1616f403e914501e219342fa88690f6a0fec3b940f1842245940008f0b207607c485b85bd052223f4161813f05c1025681d915b042245940f890b704de17540008f0b19ba1e14434954922cd00068b3903b012a00ec7cc803f22920004019813f047e07c485b821122ca175413785bd22b6379432785f510c2204c3ed926b058607e4152914d2bc610a48a78499015a226407881f5038e34da152c05f088e02420fcc095207600ec7cc813f1bca033204ac13f03e242dc10891650baa40ec13785bd22b602547cc804122ce193c2fa88690f6a577444182ab056a0c3c0fc90f9228a26bc361885305ba020417384cb059e0e52148d15b042245943279166827f0a44108916522b604fc8a681f1216e40ec137810b1f3227548b3413f827e0a948a4413f81e607c485b821122ca40ec2de915b1bca0f0c78597bb090e0c3c7cc8483027e458a1e1c10b1f32124c8b342a5810e0ac4148c0f303e242dc10891650baa40ec13785bd1e1600dc02980790f0a21a42fb4211842203cc01482a52292172c148914d06771784222860a852340ec19d8f0b006e07c485b826d042203cc02982a52292108c8b0421184220a441fa914c854b40ec0f890b706760a947854211a2b6011c0258210852307c485b833b1e16014c81d826d006e0a448a491610786108e211807887870a448a4916106763c2c81d803703e242dc1e1913f174a108e3be881313f2138c8ae43c386763c2c8ad80f51f3213a48b3916303e242dc81d833b1e1609b46f283c3228a1c7415a870516810fd61fa829122910fee15a916687eb11142f7433b8676545c8a443578312020219dc02d05210aa6016844930910a468ad848308de121c8b1914f10963e62100c02d05cd07e6020830f1bca45d4b3d95112c16029c3c341f183f2459410081f11e1601740168ead2bd6456c108d149090e3e620f8c2dd059a43e481d81f922ca459c15581f10052182465f915b267e5e0c1d78c3a83e337940fc91650402459c0f88615229e11cc8ad41f185ba07e48b2820124f60b548b380951f32084436986cb03e2172c8a481f708f2453a108cde506ad07c610081f922ca45846f282dd05aa159c36986cb0466178c8b382cd21f2184481d82ab24f60b0c1a9894903e219dc8ae82110f8e184c148914f01362caa108c0951f320b7416a82d3103208448a7926d26ba453402a84f30846456a108cde5015a2caa100c2dd059a43e416180951f3208447859167207644fc13b8201006e17041558611246e1eac93182910136351a108c0951f3207e48b2805d0082459c049844b07f645220fcc1f920760fd4785827b05ba0b3487c820122ce0aac3b987ab24c610e42208f98840340ec8a2833b22ea0a9c59641f985ba0b3487c903b03f20aac8b341f9855240ec1fa8f0b04f600dc2de82dd059a43e416187730f561ecc3d6926310261e0c92f8613098645340fc82010976352ca7882112821130e81d83f51e160b7416690f905861dcc3d592630c26453c1548f99015a0b4c6f285ed204e459c3088291001215e4079856a855340ec1fa8f0b04f616f416e82cd21f20aa433687ab24c610e48b343f5a2ce130caf583f51f31130e2f886da83f316f413d81f90ee512ee2de827b00aa1952127c16f049d127635d86d680fb40ec6f281cf08da0c3c03e960488db073c0b795108883073c81d877300fb1ecc3c180d1207609ec0e78de501e605bc199913f088201f204ac3f522cd024e0498087012911060b9916088731194161962f21f1))))) (q (q (q (ReplayFast.packedGroup 6 0x6ce2f08c2b036505160a285630abe1fc4a7f880d106e142a1bac03704da48da09ac1350e6a1ccc1ba41a5818203620a2c14509da069202dc05b00b20ed20a2c47d028a13a40d2414588fa1f343ea85750fda1fc42bc803f315a11e40a287d306360c8c05698b10dce0e1c0438c7c88fb1f543f9847d091e069223ec5750fda01243f987d50f9a1bfc2b0855f09c61f44c56847d10561f4c42280ad2aae15122bac5750fa915e626f87d08aeb124c0d2849509d21fca179c33f06260bca2b9c087189515b638f8bbb0c5231222b5c2d508d10fce37f89ea87476104265420d8746043a105c4c52f0107f61f986b503f906be06c820d041628b20b4c169035d15566de904488cf60b4233826b04f243aa233c5552015108e23384228acf119cb0a456588ce2af226cc46709b111b6233846c83b3119c0ec413f88ce04fa0c9c467032505c6233817082df119c0b7412f88ce04ba059c4670165015e23380568243119c090455d88ce15921cec46707390ab623382ac8aa7119c364407788ce01da0b0c46702c1098623382608a93119c2e743a588ce0e922a1c4670c2914de23388468a3b119c585450f88ce2762286c4670a9113f62338cb28017119c00544f988ce235a279c4671171139e23388a689bb119c44044db88ce20fa26bc4670cdd13262338746898f119c3a044c388ce1ce225dc4670c1d12c623385b2894b119c2b6446988ce159a229c4670a190fde23384c6874f119c22943978086571c008934c86ef119c3b086ed0e8d0dd6a4d84cd2fed0c0e9b180d8854b2cccb5e8b3c85074cfc15295bd05050a96152837b0d76021c18186bf05cd0c0e41686bb010e08fc9a58374854b4cfc18182a5105a0dec043823f0d4a0e5c2f1837706a622dc30b941b27ae4c321cbc37b0d76021c39d437788ce178c695855c86eb259c17342a586f61aec09c94d706ed08164da820485071aec1bd80871145081606c82830a3907ae23382a4839b18fc2bd86050bfe34741ba417788d200a46cc415f841205da0a9c07b06ae0b7416782cd040a0dfc365835b03d6057c1e781cd05ba0b3403d820506fe1b2c1ad81eb059e057c1e781f30da20d6411a83a70e1e180c9908152840b119c16e82cf046a021c0c3818105ce08142b38c070c950d66233833306ae08d436586d30ace064c0b8839710a60b9c00b802707c607244fb41559346330203dc467023a0cac0f886d307ee01ec1ce856706b205541a48d4487ef0b4416e415588ce1b4c195856706b21bbc233832b023a07c41fb83590b460552175c4670cbe0baa1d4c4670752320a251c6490c86262c23444778d72526a1e2c467078909063fa87f724c61ec412182410b0e000c14943f587ea482c23b922482bb4f140ae83b283eb352c439407b88ce55d4166801f03ea01ea19dc5cb0675127e02595e4824b1754092421d843a0dfa24dc03704da282224ccba111b9120e014801d0c12025a213c05d2b920044213446f8eca4f42230c029010e29c21d3c79b074d023e008808e854319fc173405580aa0a82223d43d157e4c82220d2630fb219a46074439901e60ca214ce1f2115108e06381bb085632ca1fdc3fb092a12342749222881b3fd42448fe887f73fa424484e91fe905162e0882f104e1ed443f83fb0491041e0a28029020d1026055876c87f718a4beb4269867a09a21fcc3f908e611f491183f908e611e427491ea87f3482468f848909d248421fbc69d1a1d0856206821481eb185c07a43f5890a1912074c02301d1033623380cc87af119c45043cf88ce17621a5c763069507c63a281f0823f018408f41578e86055a1e1c02d13e10efe0168096876b071c23389c4849f119c12741038466040a1d8c3f90e910b061fb82c0855b011c1564375817a0dd21d2c21f127d03a600a80e8872b02f424d436f8b721a2a1b5c46706dd0bf605e83a4826f0bf409b434f94c6021c50c434b8dda5dd2188c50f01b202fc50c419f833e12f42588b18860f1214241846f24250c06043837e85db61345c442bd86d648b2158c3892d250a962b3801c8523203ca7f427580220b9a137c041316908c611885430a7a2c3a118ca05195d018e9e280ef00c618ba112c75504490856118953883fb1d9436c41e385ce0b7431f82d8834f1d4c3ad83d6824b09d49338d2082370de435d823f07f2046c5a688db11e1046ec2d837916b20de45aa8a1b06f629945a5823f06ba046c2998b53169a51cc57f8b5116ae1424251411b9436227c5aa410f860e043c6148bbd0762306a087c6fd076a0efc1e58c16820f041c15e8a32820f12d425f8bf081fb14c429b8b9c81eb0b44c0940f1823615f2058c32d01e9027e2e1869081130cfc5864083803a004633f801080af1ce410a401386365082008c083016203c4043810b005a03f41588011227a069c8c28409218a015c11891951f5a469c6cb8999209e16f401d89c92316027caf1881b0f7a1ed4009881d05da091a008c08701fa0ac4078810b005a022424684952326463c8c0919109ce465c00884db231902267d184891f52139c0f1408381e2042c0878107010602240fe8125046e54bc05b874e84bf00ec1378a08842300a459f41fd816203c4085802d3056365c0d38211208a42f4c168fa303fa464a108c48d09123ea427386da834f469c7d6904f218a069c0fec5bd0cda) (ReplayFast.packedGroup 6 0x2e1c10885af099a589c2838733053e2522108c2111b4d0ae647c80fd041e14bc29e8b8300522e6c0438a6f0b9a24ac0ce8b770422084c15c93dd05d908460a1829a841f083c23a852f30b5083e58a8989086d076e9e581db277d023659e808d036312fc25e8211143102360468b3d0a5e2ccc9ce854d0265023606c8b3d041e14bc59d855b036228640148087167e12f44de8855100a2ccc922871906ba07fc0468b310d764cc20d8c0f301b22cf418881b10eba2cca0d8cb3d097e2cec0c8852f0361071e35d86a906f253520c0c087030e06041b541bb8d42132c49383a282ab004407540a78016029c1a282e682a717248e140a7839e07440a180bd037604e40238199018e1434215837e801704e40a1837f014e002c17340a7839e02f402384228017050c09c86d1001636ec3878153014e02b4712817682a7050c09c8047038e06ec0e780bd02620dfc36588bf0856143c175835a8017002c0a1813906fe011c0e78dbb017a108c1bf94890da202f41ae82e70cbe1c3c2ab8c0702a6043c0d98154801704e40a1837f039e02f40dd81c7008e0ab400580c7014e02ac1d881e28653113c0248454860f06cc59641218bb6048214fc59d0b0d0a7618383f483ef14740fb422582164b3a0c5c595044901fe304807e815f02bc14e40f58052062a074c65f01e9008601080e88207130cb36406780ce040a125c35d049508962d0842e8277042c1e241238ade089401481230a7e04ea091c2250a5e15bc0bb8329053e35e40728029076a5bf44d0975102450a7e194856f02ee14bc11280e507e2117c0ce8567043e002c20686ed1b3e0a7cc2f85a506ed1036112802902450fc6936873f27910dde0bc821f09623032112c3290ade05dc297847107e21bb431e947b0996117411f895506ee08921f8c4bf0a7a292a194c4bf097a14c45228029195102fe19480bf018628aa1e1c40d1ff106960d2930c87230b4415186eb074d0d4e0728011085a4ebc32e844f2c6246e215cc01108750ace35c8976851b29046b242618df2202a112c39112ad07f6a3193dc836710a470982b5288d06a62e285c12459068608580d080b701042af8d7d00b60ae2080c6170c3611a2076cad1159a0894569407f805a025c09e83c301da07f4301802d047e1d9414680970086024c02e984902fe01fc0c284a511e6194ca8b813902025e0c0d9889d034206a20d9d68f096504060168097078603b409c876510421c5c07082b281db010c049802d012e061425286030bfa1d9436380ed0b4e098428e85e5027225a2076c5fd0eca08fc32f8352807f03b401f803b1f8103b61f89068812311140d940338302061c3064023804600cc274809101da00d47b48f6d09123dc2076c091004600cc2748ed91d62122c76e4091804600cc274803700763afc01b803b1d86122492a403d89d2616a019c03d19f23b4c01a8f628047008c0088033012218f432482e08123004411f8571011e11cc27b40238066024401680e501da008c02f84a881db00cc0494091847e040407689a90121040611f810100be135404885510aba11cc35284ce820308fc25684a90e6e1cfc31e84c90201154636d8101847e0f0c6b7926d095a158c02f85e90ad20404989809082c30e9c98a81610db114ee35d87b68213007c00a8109021659ec25245258dfa27aa28fcbdf005228b2254c4a9161212b2267c9a9121249b428184cf12010ae605e9341015606ec0e3853b0062233c16783f68567545c12842718aa209c4159909e84e30ad415c400784e205cc19f83730fca1fa43ec8783000e2e9203ec5c5064253dc03e445b88b6226a047c08f0125130600a802300425cec4fb44738aca23220d2c085011627f205fc0bf03490ca626080d884df468428f918f06523c4c239859104de462228fc3291e26042c00880290a3e467c8c791a10c9e23645f5451f86523c4c94b951722f50efe1df801c8a3706f40e4860c826b151c09a446b88d6146c28f852525311376014833a8383031c21581c081fb03f42bc8b9887270e9c1c984dc816f02dc292943c82673394b24404982864a0c7058049026604342f99317010e00a422584450b96007493d82dd04a605a4b7296ed1a31173e02498b48b9347042ddc6ff2379154e1bc924a84cf1f6c3ec9559293101de03b826688f31f5c23c415b8b820dd200cc38f2bde02ac6c285a7053a0c2cb5285530032056c27e89ae8b6719a401f8840807b00f401c803f1d6116c602383f70765168e9128701244d03de014860901ed0e7e2ab839f0dad155e014823f0aad062e1ae82e73086062c016801c83170f84350835d093a062a2cbc1c30192031c21584fc824f005400f81270f6d066610f8131017a05e40cc458f8ebe1a8446d871488774b1c21d86070c02253221dc45708aa106c21d45878b2a165c3384581920a61e2236c04308da042c2bed60b2cf615ee05386368af314f45ca4575929201da2b1c017003e159404845619e921bfc7a3455f815652722a2c44b0039142ea8b801c89931724264860a853b0b3c14e44d782d20b821d2c105074911f6085801c82d30b0c06b88b6828b05140b441e7828a079a23cc1450e610d7e0a2885a83ff1a6c23c828303fe2ccc1af8b2e88f32cb45d8869b06ca0a0c5d643b5897a14b21c3ca33010e2a1a1a9c5c909ae0d4a0a2c1450f39)) (q (ReplayFast.packedGroup 6 0xb6619e82d885d71c048bc91ef20d20c8420c42d9a0d20aac10a91ef04d245e419089730f621f9c04e8fc1005647a40e881a11e5a479c0b9837284d3056c04e8fc10656060210ac15b070256f20add147013a3f041c191ad20d2056c01b81099e5a11b4084813d0511056e04e8fc1070646b40e7838120d20aac1f483e30dfa0c3c19c91ef0cd2107204ec09d23de02ec0a74151a3de020c8f590692cf213448ea409d870241a415585c1013a451c08e8151065607c4185948b0cfa0cf41a390d706ae3cb4210805302b6125c3d582c30fb634848f584c705c203cc4314151813a451c834803b07020aac2e091790642092444687b10586217c24a91e902a246b4380841882a345e408e9069065a074c185948b0cca166433c867d02a24f64503807d80fa3cb20a8c215098e05445014215a0d245e44b691ea813b0274834803b0702184415585c104560c6c6628669049222348d687ab0f6a0b0c3ec849523d20bac8bc82d9080e47943d4821513be0bd42e8804d04d2435a175c1d320d2170412487b110be0ccc1f386fd0d150b6624a84df23d105b6ade9146828b05b40a242b986ae0a9e76c82b71e8d0a8e3b2808b25810a7e153844084eb0cb424f426782020a8a130c2d10739094e8f68cef2115005e00f8017011d0586084828881071b4404181610905020e368825301060b9a129c1610da20efa0b0c25302c2021c36889cf0039094e368801d00fe08020b0c6d10c02182436686c7010e0b8404282d102c1086e10b821b1465068e2e08cea81cf196497340bf9e721c842c940b98172039c16e40b9810e007c01384ef0172068c28283e3076e072c05f8fb483b7076cbc085132805093e7f68d151ed109368f590d72bc23cb20c0c0a70302093a10cc3b70dde0382108c4e10052606a0ddc2e7047e15640dd420f8ac23d0a105c33f04ce49820fcca6f14b229cc5328a6d07a60bba0f4c0a7268100961738b79004a00740088b84804b2e140128b9106ba55f45cd85270056491421a93dc804b0d740f487ff0f2e1184abe8025173507a62308213080a4ae43ab8b9b289a2e7a0f2d54d0ee648a20f0c65f0f3607aa045c029047e1b2c4b34085803a022c04286092b060072042c01d050620d404281e1047e357c4f18027119107869bb813e837b0b0c06b83a905b10696021808f09b231620cfc1070792067a04fc66906321c0404f41599d72166c962413582b204d40d58c010a7e069209acbdf01fe279c06c8135037a301209ac0d901fe2a2409a8bfb0a564e1c600850903c20c94297858f024506f60de93b7180106f629e81e0834b2f7c09a8bfb01fe2a242849345034a078209ac1e517d607a46008135037a2cfc30086070a562f7c1b881e10a5e0b9c008801d0da214f464b8c04837b1ccc39b827503d504d635c81e9180206f4c1d8135180a20f41ae89bf17bd04d635c983b180a07a460081350e66589c5ef8bff0a6607841ae836d2b962eea0f4d3b7026b036410481f9180a2f7c1dc820b17920d9c1078c0103d204d2107c54103c1082e0fc8c0501b22f7c9e588030ff2058c23b820a826b04d45ff420ba50e082c5ff41f981b207e45ef8bbb0d461d7c1078c010566266c5ff835d0a6a0782107d44d05cd07e658a8c0101b22f7c1b6853f03c3574c0f08bfb0a12079607f8a8883c32fac2b7852b248a06f43038581020d06f618f801108aa10b408341a597be09345dd899107722fac0d296c117920d9459f41a586ba14ac0f981bd034a2a220dec36711522f220ccc2d503260b9a0bccf8f0636586401b82490f561ec4931885f02f23f9c1f98fea82f305e48958495224d05e698e83810a4a0f9a093d08b1ed2125484340fd824e178c08f80fd10b23e5a093c347070a15ac99440fda2b20d1c20580f5ae9200ca015c20f01fa0b7416180d703c2087c01580f5024e04c40de84b10039049e10f8087002e007c063808f0bad03d61f083df010e0dfc093813101e9049e0438081043e031c2eb40f5810e1a843af86bb01020b7410f80290586035c297839101ea05e42eb40f585ba0974aea82528057083c07e82dd03c2038c10f808700520b0c06b852f285e066499b8015003e00ac07a825d04a6104cc1e80b281eb23a41bf402b83c211f429781e1041e066407e942f024e087c04380f502864c8ca45840f0055078607e852f05ba0b9c16180d70375053608580a7003903f610781430a5e083c10881f90a7a086407e82e716ee1d5c19781e10e4e1b8439493c92c4a589c22c84c504c22e3c5bb8a250272614c53787ff10060534418882509ea36a416393971711078610c81f90a7a0cbc107821101fa0b9c5bb875707de289410b823f053e0784c2988030ff61e44412835f0d62079419382b9168a58fc23f942917120b1c5c142b98d061d94b7e863f074e1bd41aa41e58a7a079214fc21104c305ac16384e083c308640fc853d065e084407e82e70a7a2d5451281e103cb18a459e41e18eca18b43968b770eae085cc2983270ffe1fec3f087eb167a03049d193fd06420c6c0f081e506860e2c5b0826116d1086610882e7255a083a0fcc20f276e084410780fd14522e7425f8b7b268e2e7c09c81f9028608642d79473170e0dfc45941f994e62dec1ae80f706da07e210cc2190eba5072108c20f0052021c47c80fd057224cc5ce8b9f097a) (q (ReplayFast.packedGroup 6 0x3d41a6825d0a36071401884e709da1b5411440318096061c01983f7006213b405a80b881eb0424a21800502ea11940ab8f8f249a13a4093854f014212541e8407d866601f41a3840b05a603d2002c1092886012c002832b25d6077422a841e800b510c1d6809d09da001204ec4650365001608983ad0396027476c8f451e8e3c1c2de8129000a3bfa094c4652885027608983ad0396510c09490892452455c28887ab028a119404e41458c220a7a094c113075a072ca21827b0bf2422c81a84d30e0211944d5902282274234915827b1e910426285861c81fb045c271921a81473d1c16d8f1e81434eec914406b8472020c035409da25209ec77f409b8cbe19841c9407d868e4ca42f38ccf05bd01d6250916a80e337448ca406ba11a3d2413b9196800b1844002400d887e4232004cc0705fa280a001c0032226003400484652fe9002604d91e3001247b4834809b1f8255343d587db00fa000c8898815264201c41c7914701420a848bc4009a3da026c7e0809d22f20024035914700ea02868f6906901363f04aa687ab0fb600348f58003222620544f082c321ae175412b406b80d647b4834809b1f820adc1988b2c801347b4834809b1f8255343d8885f001102768d6806b23da41a404d8fc12a9a1ec442f800d23d602741958337228e47bc380866906dd027603591ed20d2026c7e082b7165901ae8f6906901363f04aa687ab0fb641a404e917906420c4c035816d23dd027603e82a105ba01c6006800300e2444a04dc003222641a404d830f013a46b400c91470626055c8bc409d861e41a418e818122f1026e0019113047a47b483491ad056a027400680a101361ab422b8bb2813747b404d862320d2027400691eb1e5a58143d8885f014502868f6809d001a01f405040a3883247ba050c457134d0276001911300b7042c02d409b804a01f6006834480e30b0c166824c80d7000c8899069063a0c4c8d6838f228d00360019113001a41a48f6806b056e0ad47e091ad08fa35f2035d1ed20d200348bc8003222601ac45a90d704d6020c8f7832100e201f433286690cce451c8f2812912e61ec442f84190e021bfc8d691e9071e00640ea830d038e023203ec08323de41a40069179064201f420e84b9006e09ac11b8f2d21ae0a0caf3407d8006444c055800d22f241a404191ef0e021bfc8d691e903aa590403e4071a3da020c8f79069001a45e41908fc1007e01c438091ad29f2020c8f78003222619a48a3838f264201d624091d880e347b404191ef20d200348bc83211f824a8c3d8885f083101ae006800322260074007c02900b601fa006c003222608d4080800d180e57bc089400da3da000c8898101001a41a404191ef0b8a01c486b82a11e5a108401b80532f5a1eac3d887db10be0b7416195db04b100360418003222601ec1724009a3de47b48d6870120d20c8c20c4003a3da41a41558611013a0024796800d235a003c085806b22f20c7400191ef010647ac13c8b1704821eac9318293261e026c8ec884b23d21c141ec81ab2939000e30882ab0b821c0403a92630526000c04d82490f621fdc1ec81ab27c901d638087f507b206ac0d040058cd2001414f941680d70024796800f021600348d68189014e4dcc1958337228e0abc8f7400f801a46b404e9069055617047e0803f1a66331493191470f5648dc9518245063a47bc8bc80832b725fd2006c0091e5a027483482ab0b8200347e0803f1a66498c3d5923725460c3c0d2818922f209e419091eb010647ba006c1090013027430890690556170470e803701fa3f040a8917904ee48dc3d587b324c61e0c149800901360284051800d235a073cb0580d901e6051403a400da0d20aac04e80370b8205448bc8277246e1eac931930f00d6184414786350526028404d800f00121ec43fb87d90fb6204c07e8fc1008e387418e81a7001a451c08e815b0346163412d90d7306a0b2c1d987cf03ea47520d1d17920d200dc2e08277246e1ec442f87ab0fb6011c1158857034647ac041925d23dd068e23d85d321ae0ecc8ea415b867a490c0ad400d863a0a4c050800d00120a3c60782f105e60d0433584790595056e8bc9069006e170413b92370f62217c17591ee82a303f47e09069006e184415585c102ae46b40a8830f06560cdc124914723de11043d5415181fa3f040ab91ad20d200dc04e8611055617040ad91ef010647ac3b987ab24c61f6c14782c302a2435c690833d2486451c17b84e523c9056e07e8fc102ae46b4053804720d200dc04e86110556222419187ab24c60a7c14991470136579404393e482af0ccc0c040fda0d200dc04e82ab0b8234cc93187ab0ee60dd491b92a323d6435c13b80830bc645e48f782e5111204741a391ad02ae15ac131406ba0d200dc036809d0c220aac0358277084209ec8bc91eb010647bc0ad8fc11a66498c3d58889254646b4187831b01f9056e834815b03460c3c0c0415b8dfa1c04af991ac80d741a401b809d0c220aac2e0923700d61eac9318d3305263f0404d815b005204d20adc517316246b438291e8813b08548f7906904d245e4190815b07020aac08e809d29160c341968665235a1c0425c8237a0d209dc13582791e5a435c9bb91ea813b056c08e809d1f82011c1349179046e41a416c827704d63cb486b805d011e06141a884db0061) (ReplayFast.packedGroup 6 0x1bc02f82010086024c04780111abe20d409f818502fe021416781bc80df3da403780b1082e03c436882a107a2115c07f8a6a81e33fb407882a11d7d03c60588f6900de1ddc2d98f7d25d63e5a076c0b1082e3f447b4803f00de3afca9b8785102253fa06fd57b05221eea06ecf8f04da11947be406f9fca01bc05acfed0162105c0a7406f82ce02c40378fa302e63afc7b48321072e2804677406f8162059c03780811d7e60cc40887b51ed202ce05880391fd609142d9826d1f6a3e5c03e8f7c80df3da4058868319de3554187824f1f1e01bc1f540b19f8213b47f680131f8200140008feb0b7e3ed47b483eb0646090c3d8885f2fae138c7f140af9fda02bc33286691f2e0e3c19a40af9ed23fb405880af000102c600083331fd602c42478fe68163074c05884df1fc502c67f680010cce3da405795d700de1bf41278202815f170c7d180af064222c2057c4651401026609d801c807b00a4be7803c812b48dc0f28c9e8123048c9a24089875a0864676406981c2066c0874065852a05c2030c36317d1012e17f83cb058900f60148c8080670f7456340318006000405a402780920602009c0130002000c01384ed000e16ec8e14027a38213b4003401389d2000a006c1b303d20faa003cc510b45000600180050002003427680070a161b6a003c00709da0ccc03e8ab91699003600180050002001c00680130666109c90e921f210a11542db85ed09da48840ab811f2cf234d481392eb058613a428d817922a5004e001800500021874006c44b003a004c03280610a360ccc0068c588027001c842844b1e8200dc2a286d12aee138c925922122a6025490b40078026001c006c4e909da04e4199804b00620fb2003c01309c6001c02584e9001a616c0138131006611542f1927b0e12146a019c4631b51009e025801309d2001c19984e309da0034018985b01e208cc1848275186a009c22a8da8804f616c1ae82330be2172c2f185291b5207e42d78609095e0094076823b004d00c6119934930da60ec49a85ee801b004c018804b0666051c13a83090bda01a427684e909c608cc6b992dd02ba4d7420d84ab016e0032018c5ed00d2012c00983330466072496e894107624932013d227007a421a009c01d000f109c3124001800a000c00084ed0db6001c27690ef201643b427190e50cce055c7be954d0f62217c75084e921d1001e2768001000e0ccc36d4007804e138c01880072106422c33389d710ca217c7508e0c800f009c01884ed0066001c0ab83571f1e01bc03b803713ae004c43491590f6a55347cb407785723afa037c11d01320e3c0e480af01660c12019c0270062126c019403da2aa0c6c33d403389c613b4003815706ae3afc79f8f472a9a199c3d8885f09d23a847a14031809613b4019908d004e00c424d8f48806712dc15e81cf02de49fa018c4ed004e423423684b704be3fb2013c4ed000248a436d815707f500262db908a800f1b6c000c009061e0ccc19c832d0092545c00090e704de3d049109153210a496c19f8d71022e138c90b4001aa2e000400384e30122008c0188033208a402c81a908302e6009a019c5c50ce6091a018cf111dd63c1c76c80891e7d001e0038f111dd63c1c7998ed91d7e0cfc01d881d0f725292003d25b006241148058007206900c62e282470f661e0c01890bd177e4372018c5c5048e1ec43f3885f0f661e0c0188173177e313c8a540318b8a53cc89b4001aa2e465c7a490ef000205cc07e820a804f0cfc18a89df13a60dca004c50b0d96055ca8b804b001202c405c40098da2012c27185cb047e00cc01e8359004e074c09c93c306fe32ec08d81311572278c6d4860905c100160018109000a545c2e580090666138c018801b02ae1b2c019806f017200f4013c33300ee1b2c025835905c2278c0138413025a0dfa05cc30123720d6a03bc6cb180e13e41f3406f82120014a8b803100661b2c0ab833309c6172c09c837f06b607ec8dc803d06b2078a01ec6d10e7e197c34084d680671b2c36981570666545c025811d0162026c1c982e105ae00cc28d813906920dfa019c11d0666012c13a845306f65d22018c005021249ec2f1823306661b442e586d30d96047c232807d0a3600340c3837b265213a416a8c9b0731003602580f109d2333464d83e68013000c00285cb021200340188139030e04f41bd93290da6178c05e82d5059a11a40818009129201da018c005021200c405e8033088a1b4402483eb0bc6586c1bc8369295a492c271801f0d961b4c36880490b9613a4c2d830f09d2050c28a85370b1100ce2f185cb037e13a40a186cb06f2616c0148c07098e492c11485748063042400286d10096178c93d8031039602d41ae84e930b602741de4031823a0d1caf28709043a0482006c003000a0424368951700964b4c1dd97cd006200342718701006602d427480b9093e051c0e58119186611142808c4100de00f406f40b9809617bc00584e911ee0372019c00502121b4401980b589d21c72019c031000a545c1dd813901c100c609e8109000a1b4402483eb06560c3ca8b97cd07760d7402586d30d9600f427484e30286145438e8c510bde5c6405e85cb0be21114300860909fe12bc6478abf0a52321457e85ad0c5a07da002c10906ae0b740849443000a05d403e81570666119400d804b05a6)))) (q (q (ReplayFast.packedGroup 6 0x24ba039c00300e600f43138f4680e7355476c401980ea01cc0438083166a201c7888077010a0064044408385ba0b0c06b80e3075a021c04781ff2afa09fc15296610a5e115c227843302c6020c3038c9b0255023e16e80e3010a022400c81952b41022601488b5010e092c788818100ed01d60398087034901ce03980110216017a039cf1f00e63b6400180831e920c8c67740739db23c7c03a80731e22000c18e8cee80e701cc1a38f07011e0c5c76c407580e601d47a3800301123b6203ac07300060cf4079803900ea43ac02980790efa1f6ca4c8585007a03cc9148627251a422203ac039067a03cc03a900b21da022615a8d5480e7000c19e80f31e3e012c01c807306c2432403ad5fb1a4101ce01488b502ea115c0d98b3480d30cf4014806900ea01cc117849d0ada4702039c175068e072c04e8b2c80d300a40448097068e01cc45a80690419025e0448239045e023e01488b5060d0226a21829b00e702f4039871d043e165c2eb40758006012c78f845b219100f6014813500ea00f40d981571f1d02166988f46807b00a40128085021604a404280ab0052077c085807506ba0094002801b0da611a445a826727524b4c37b848f0079021603a8029004a04d41f582a105ba1194a2182d106b101d60148025026a11f47c7846508ce00b4be4407381120382038c0f30b1501b606481c080d74184274905909124172025c06b237e473c244804a80d746cc8df8485239d016e021810b139e0f5c066808e809713a48e54041a5aa00ee0bb8006805f00bca8b8d2e805f1da49b1800f005e5b84014886b293a167a017c769258211242c181ed25a9003e01496e1012d003601d80351db1001e0078007005201b4006400f800e00bc7c7800f00520074020857d018100be00e805b0109003e00e80070366016c1f5400780520264003802f00960214007806b00820744c588225019615ea007c35d000e14bc039800f0ade1824c02406b80ea01ac38080708097001c297804b001e00a451b808501762f843ae84a701b62fd40e880d4805f001c01482dd2cd600ba003c0730cc2020c014823f015e001c02584cb0dda246465f80a517ce14d40514007800e01cc041828717d902be0038073010602bc1ae806d0e3a01cc04280bb005228dc07d878f10022f8410b92b907fa037c601406d80da0212057c08500da01cc04c8085000e020c014871d045e2ef45f0813d15160dc40678f1080db00a428b400780e6020c00380b501ba01b4107808500820aa405d87550c9a0b74a5680b30a82028a036c073010602bc04c82dd005e055c036806b00e21bfca20919081bb01cc0148083015e03041078609197d03060b08084816b01cc0418661005202d414380a4816b01cc0078083015e15840428609027502be0038152814b32fc99e8be8802700c40098b4081332174039c0af00520b7401780732b3a488a039c0af24520fe40579229005214bc24a848f0786173c001404b91a60b74041802f0096182404c839e809700bc041800f0ade0d74c02815719fd003e014800f0ec20b74145802f00964e1c068404b8c122fa2007c2dd005e11bc007804b00e62cf41b88365150e0a0c5e34073805201cc068404b801e11bc330802f017600a411f864d1666147c5ee8be100e65a1406c81af009603ec3c686e907822f2cb7080dc80e7029407b400f805e003c0f78bdc809701cc9828a7c801f00bc05d8029001e012c59e8a331806086c3ab83fd016a200c03992d1150e028e09c80d8809700bc05d8029255a03640d7863b07f9003e0078b3d255a04ca007c3ad08de020c0178029047e030406f8c030756012c051879b001e52ba06fc029047e4ab4bc19685040a037614481e0818311bc3308029018228cc51b83cd06050306237866100e603049b19305026d03061d6846f0cc2020c0178029047e300c1d5804b300a001c0e181cc816b2f7451987af07fd02ce9ce851f01f22f62058c1b3059a4322057c5f10689026e19b8180801316f40044095887a402a042c02f05b901f60418286805f00bc037c60908dd017e1f58b34805f00fc017805f00de00ac248800480df01bc59a803f000a105c49d8a1104f26012037c029007e3e3c1f580c108ca0eb403784672f820ae2037ca1d273a289202fc66300bd00be01f802f0052105c00292ad062100be017805f810600a411f807f05ba18fc0f081eb124e0074014805f05060de408783e507d632fc78f405f8eca18fc1d0805f06fa01bc6828f8e80df00a465f92c480bf13cc1f283eb03962eca01fc0b500ba02c47b48417007e1a0c02f8ebf00de0c3c1908323049e3e8c7da811d03e201f440887b5015e026c7c783d1012901f602f8ebf306602c2037c05f1d7e02c403784390f6501be0588f690b8e105c01f824701ba092202fc05f06ae3e8a02fcf6901620c84037805f1fd101be03f805d80ba0b7202fc2792c850176058805f1fa20b0c7b4806f010a01747f688af19de3e8c191824f00fa3ed202ec08500be03b4161805f1fa201bc058841700b90216161805f1fa201bc0588417010a02cc75f805d808601740498083089902ce7b4806d04ee0f443688fa2810b02c47b48fed29fe20443da80851d7e02cc00e408580be3f44161806f01fe0e5a037cf691efa01bc1368a0106ae3afa037c0b101be3da202fc06f003a) (q (ReplayFast.packedGroup 6 0xc45888cad0eba008c6544031802e0004008821f0a5a1864063801902ee0ab432c4017802e00c2011c38d0269006600c802300632c5465840238032005e9db80ff156a005c6404019990200640118cb1079604d2011c019075a153437688428033006465684bf01e6008c65881bb123a2c42011c019133a32b200cca491902008c658944d0031008e5248087156a005c01181431861008e0438ab5002e06741e38425043e021c55a8001002214b465681770c3202442b380c9018e0ac200cc54d0dda00641d688428033320400c8001012232b200cc087156a32b428482b31945005e10987570dfa110c92488030f422c4400b8019195a15040be4019802e1bf428c854730b5005e58880c30269002601680038046000c15d803101d200641bc8009002246e49e0812f000200a405e815505ba1b2c36981d7020207ac130898b0de2005c257855b03f900c60118019000600441bc8001005205040aa93dc8047006400182bb06f200449e080bd01ca062c16e83a1095631c414b934313161aba00cc01100060aec1bc800923724f04097800100520c3c00c82dd305e008c1d084ab052e0a54018846b03d500c61388141004a5fbc0a490d12842418200cc001008a05da001c32b0022000c1bc93c1000200a416e804500320e840834019872a152a00bc1d7072a0812001c009002246e49e0812f0002005c02280190006009e0148001010e06dcb30835316690066014813506ba0044043801918c2298c599814b0b51006606c8029026a0d74000864f0ca2012c00c835d1fe2052c06c8209035a057c24c8797109a2f7200cc011010e03cc1a7838712be06b4ae98a7c802f00441bc80090002000c597401381de041a004c009249a0de4016400d8576012c3278f2720c209ec005c1b11679002600882dd018a119416e94ad0002001615d810680073184246895e800300040018005082e2c4c000802d0012002c3688157014e416402f8182801700b404d80030022510c016800b0666000c0168011288600240058379249a00048468029116a001420b908b20b206cc3808bed08221d7c4b280e68017000c0028417005a0044043837f00da01a2004c003000a105c00884570006043408280050002004476c8039005a105c36886d30c0e423416e844f3066203442f807521161c0404f83d5083240d4332830f02d2015a001c00d0002004476c802d000600e400581570062029c099905880070b74161800d00020024001900a801300040088ed901e6004c844800900aa019c8374013800200b400880870bc64214abe802706f21dec92683291b51000e00080111db200b401480f300a601e43be87db2bc255ec12c8255211241bc2c6833d0da20cec180908d00060c3cbef400d8022175c16e8227043e000400b82cd201600040088ed900a60b0c014805d001a03cc00980790efa1f6caf0957b21120cec83740179f1e0234093401380022c4a005c00100223b640168035013600fa000c071005a002c00082dd009e005c18780130b8200dc12387ab0fb6006415a815700790066038830f01e600640278017002617043e0804d05ba0b0c06b8001005a0d740438b332afa0bec59e9661248a15241d285aa809f00640088071001600b4002841706f213ea01ec2c301625784025401980320b74038830f00261704016835d007a021c01480f32f7201dc5b78b3514d61f041f78213082a0ad408a804f00a2200c05883e103ce0f740c7407780320b7400880710026002c016803d010e510c13d82cd1bce2f5c53f897f06f218cc1d78be280330b740088071061e002c00b801928860b3404290c280e7004422a406d820a08cc016808705ba0dfc03682d507da0a041f14071804e0002009c01300020c3c013c1810059004e000802d014e002c00880f3073648a42de8071002658c427187748027002c00880a104a50006008802900ba00041538f8f08ca0254029800b057e09ec07998a50f0a21a43ee4001802600040058011004e02846aa40278052124c02e4013804e13ac0088013082e00a402e800b14aa124c1288a1106460284b2140278026105c0bd401387d600140398002801700b4368800b082e001401380130016105c000401387d6004a022c01101d5009e00580270059002e01e80450c4e00b40088077021a1b440d480f30016136c056927b017e4a34702400b80164e6c03b400b805a002c03b404580ee00b40058077021a0114a628082808b004403b810d09825e7c001852f00560a7496980ad008a492a041c02d00220d7401e85f1010e5c64201810d0982195c43d87a110a2628c5828b7717ba08849698553184901de001802d002217c41ae803d0052017429c91e30926150c32b8cfd10f621f44d8811110a22014103821f31465e5c13e4075805a00440ab83bb00cf59e40718265021a011c2d8806709b5017e67683690c7101160238423085617ca016c01d002319fc01686db09d60044085817a8023004402286a52a29011601686da8033001400bc01900ea004433f810b008a021c00b9607166a017c29d857280eb3d1c00c8ed9082e000478f82b500e713b40094019803201cc008810b0cfe2cd42b9805f8052155402e4019803201cc008810b00be0eb4014801102160174001803d010e2cd453580c30c4e124456583db07c22dbc5b38b870426) (ReplayFast.packedGroup 5 0x84401280bb010e12f45bb8a6f15a21d6c1c681b92f4a043416e8b9516aa2da4c348038800b1bf4abe8475010e55f4b8c8005050a1bf40148025000602ec016835d000204cc25e86fd16ee2cf42da93a1111d001637e8003017655f4016835d010e5c640028b7715a20f3444788030f424c7c0da8b69031a06445ca86f91aba5602002c029006e0092001c0010052000c01284bd006600b40068003000a3394043957d2e3200a401285f106ba16d45bb8b9d131e1ca423a8400800b00b400180332afa0d745998b3d1682009cb6180d88007005c00d800300120b7400684dd006655f400094ad07da001401686cb0da60044166810105a200c405c4009805a003436586d30066002400982dd00ca0fa2009c00d0022006c0168009002e00cc9e080128007005c008844f0036003401993c1005a000c01f8013057500fe0068607005a1b2c00882dd0bc200cc69a82d1020207ac37b89491a120fa401f4003802e0044227801b008a34d40014045801a00cc00893c1005a004c00480e104a1004e1f486f71ab9000e0168011001a46e4abe800105ba000c18086cb06b601ec009403f801202e2006c03f09da003201ec011007900fe0088457002d00360068003800600b2006c03f008e004402280172afa000401480731a6a0aec0068134808f00cc07040458066038401f8011005a000400c804b008e193c022833d0601011e00880292faa0092022d1d121a216e4092403f80660fb201ec019009609ec03540338d4200cc00b80bd0c6100ce016803306660f8a019c011278255f40168001010e00a437786a105ba175c4818ced00661d14168828d0946573200fc01108a2005e014801f002d00e6ac08abf05f20b0200fd57d000205dc016835d0022021c00f8c0d2e3200dc5598c7f161e1d6cbcb88030ffa1e843fc87cb007a00fc0228caf00c2076c65382990462030c1428038808b00fc00f803718fe1d6c0088c0d131217aa01fc03717d100f62bb8be880070ccc0014037897a000200fc4f1000212f4bd4875b003e011c01b403983725e746178dfb2b01007e07280010052007c05480ad018e62a42a585030bd61cfc9f44037805a0004bd4835d0bbe10543fd87eb097a00a42a580d300720e2401b403981ca087c27e85db033a065c32c91b10766148201bc001097a3284069821f0052152c313802d2f520d742ef84150ffe1f843fd80e503e610ac62986b329060ba401b94ad0956018c25d8447081202da01bc75b07de02ec2bf8c0b0c6a0b241af899f18cd00d60008029044500c6261898a804757bc30b82e280333c7c79384851e3a12242748f22802f0b9c00c80171902))) (q (ReplayFast.packedGroup 4 0xd14004800f0da2004415d865f0002182401d8013308a11a2009d491069637fa000c0090022003c15d865f00010046007926f00364c82007c01d001201fc004800b058e49bc15d800f01020b74b708012801f002c1638007001200bc0088273045a333a005c04301260164005800f0081002602d80090039006e31e82a28033197c0ec400186660d6416e800101dd005e00b8159091a3cc200bc159090e4b12009c63f08de01bc0c9808b00760de41d04009814e0022000c00103310046000816a801b000465f400b80026122004c00101a1001600082e6800728bc000c001043e00442eb814d000300b40018181000a006c0018009001a000400b82dd005a004404386070dee07ac0ef843102d10006016800906f20014001957d000200a40058011003d00360068009005a0de416e800500220e8400b80130032007ebea803d249a007a00cc003005a1b4c3658023005a0de4187801b0006041400880f301360ca492697d5120e23d4a2a80490b7e262c6c18522802755f401a400d8012000c014801100320004abe800b802e067c016837905ba041408683af305e00841e74009866600b2002c02b001200140148025000602ecabe8001010e12f45bb8a6f15a22e743ad81b92f4a2d541ee8b6880130004abe800b00065cec01493dd01ca) (q (ReplayFast.packedGroup 2 0x1f400080090cc6478a000c00f058e002c75380010006001a005c00f058e001c00080032dc2003c0088007058e002c0008009001a0b74a568017001e0b1c2f78019002a2934a7e4011800e003c16380010007000c25f8be8801f0004003800f000612d45f1400f8c120004003984102ca041c39282dc8003) (ReplayFast.packedGroup 0 0x1400184ed0001000e001956a8003000400491e28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36483 : (runProg 6 (evenMask 217) (s36483,get4 s36483 0) p36483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7176 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4710,(R (R Z7780 u104 104) u118 118),(R u79 Z754 79)⟩,⟨Z1629,(R Z5412 u86 86),Z1629,Z1629⟩,⟨(R u124 Z2681 124),Z6500,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z172,Z3843,(R Z7271 u82 82),Z172⟩,⟨(R Z995 u24 24),(R Z4944 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1934 38),(R (R Z5714 u36 36) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,(R Z6654 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z379 u24 24),Z4158,(R Z7429 u108 108),(R Z379 u24 24)⟩,⟨Z1273,(R (R Z5138 u36 36) u96 96),Z1273,Z1273⟩,⟨(R Z2237 u108 108),Z6028,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,Z6790,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z594 74),Z4406,(R Z7653 u104 104),(R u74 Z594 74)⟩,⟨Z1447,(R (R Z5272 u36 36) u84 84),Z1447,Z1447⟩,⟨(R Z2504 u104 104),Z6244,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3355,Z6929,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3682,(R Z7194 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4776 u84 84),(R (R Z7826 u104 104) u108 108),(R u79 Z788 79)⟩,⟨Z1765,(R Z5536 u96 96),Z1765,Z1765⟩,⟨Z2755,(R Z6544 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R (R Z7292 u82 82) u118 118),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R Z4981 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R Z5775 u36 36),Z2015,Z2015⟩,⟨(R u124 (R u106 Z3003 106) 124),Z6692,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4216 u36 36) u84 84),Z7465,(R u65 Z446 65)⟩,⟨Z1303,Z5184,Z1303,Z1303⟩,⟨Z2339,(R Z6074 u104 104),Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z6834 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4472 u96 96),(R (R Z7680 u108 108) u118 118),(R u79 Z657 79)⟩,⟨Z1493,(R Z5313 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z6286 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R Z7229 u82 82),(R u65 Z62 65)⟩,⟨Z885,(R Z4860 u36 36),Z885,Z885⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4054 u84 84),Z7339,(R u38 Z263 38)⟩,⟨(R Z1102 u24 24),Z5051,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u38 Z2046 38),Z5853,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3061 127),(R Z6726 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4270 u86 86) u96 96),(R Z7581 u104 104),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1345,(R (R Z5207 u84 84) u86 86),Z1345,Z1345⟩,⟨Z2364,(R Z6096 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3255 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,(R Z4534 u96 96),(R (R Z7716 u104 104) u118 118),Z705⟩,⟨Z1510,(R (R Z5341 u86 86) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z6342 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z6994 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7246 u82 82) u118 118),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),Z4920,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1913,(R Z5659 u96 96),Z1913,Z1913⟩,⟨(R u88 Z2903 88),Z6619,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4106,(R Z7370 u104 104),(R u79 Z331 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5080 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2170 106),Z5982,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,(R (R Z6762 u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4332 u36 36),(R Z7626 u108 108),(R u79 Z556 79)⟩,⟨Z1396,(R Z5243 u84 84),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6906 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4588 u36 36),Z7745,(R u15 Z732 15)⟩,⟨Z1545,(R (R Z5372 u86 86) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2623 113),(R Z6443 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7014 u118 118),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7180 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4728,(R Z7800 u104 104),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5467 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2690 124),(R Z6514 u108 108),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨Z180,Z3854,(R (R Z7275 u82 82) u104 104),Z180⟩,⟨Z1027,(R Z4949 u86 86),Z1027,Z1027⟩,⟨(R u38 Z1938 38),(R Z5728 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6667 u118 118),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z390,Z4174,Z7435,Z390⟩,⟨Z1285,(R Z5147 u96 96),Z1285,Z1285⟩,⟨Z2249,Z6040,Z2249,Z2249⟩,⟨Z3200,(R Z6816 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u74 Z605 74),Z4422,(R Z7662 u108 108),(R u74 Z605 74)⟩,⟨Z1465,(R Z5288 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6256,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,(R Z7199 u82 82),(R u65 Z29 65)⟩,⟨(R Z810 u96 96),(R Z4783 u84 84),(R (R Z7830 u104 104) u118 118),(R Z810 u96 96)⟩,⟨(R Z1788 u36 36),(R Z5541 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2773 38),(R Z6551 u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3990,Z7298,(R u65 Z225 65)⟩,⟨Z1082,(R Z5008 u96 96),Z1082,Z1082⟩,⟨(R Z2025 u104 104),(R Z5780 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R Z6703 u118 118),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4237 u84 84),(R Z7471 u104 104),(R u65 Z452 65)⟩,⟨Z1315,Z5191,Z1315,Z1315⟩,⟨Z2344,Z6079,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6838,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,Z4492,(R Z7687 u118 118),Z669⟩,⟨Z1497,(R (R Z5317 u36 36) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6306,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z6978,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7233 u82 82) u108 108),(R u65 Z68 65)⟩,⟨Z889,(R Z4865 u36 36),Z889,Z889⟩,⟨Z1854,Z5585,Z1854,Z1854⟩,⟨(R u127 Z2852 127),(R Z6584 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z4062,(R Z7346 u104 104),Z284⟩,⟨(R Z1153 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),Z5859,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 Z3101 124),(R Z6748 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z512,(R Z4282 u86 86),Z7596,Z512⟩,⟨Z1370,(R Z5223 u84 84),Z1370,Z1370⟩,⟨Z2377,(R Z6176 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R Z6868 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4542 u96 96),(R Z7726 u108 108),(R u74 Z709 74)⟩,⟨Z1514,(R Z5349 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2569 113),Z6406,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3527,Z6998,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R (R Z7250 u82 82) u104 104),(R u65 Z130 65)⟩,⟨Z969,(R (R Z4926 u84 84) u96 96),Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z5671 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6624 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u84 84),(R Z7379 u104 104),(R u79 Z341 79)⟩,⟨Z1235,(R Z5085 u86 86),Z1235,Z1235⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5991,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3151 127),Z6768,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z573,Z4354,Z7635,Z573⟩,⟨Z1402,(R Z5254 u84 84),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R Z7750 u104 104),(R u79 Z742 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5378 u36 36) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z6454,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3586,(R Z7019 u104 104),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7185 u82 82),(R u1 Z15 1)⟩,⟨(R u15 Z763 15),Z4747,Z7812,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5510 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6530,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z189,Z3873,(R (R Z7281 u82 82) u118 118),Z189⟩,⟨Z1046,(R Z4968 u96 96),Z1046,Z1046⟩,⟨(R u38 Z1942 38),(R Z5743 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2990 u42 42),(R Z6675 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4190 u84 84) u86 86),(R Z7442 u118 118),(R Z401 u104 104)⟩,⟨Z1289,(R Z5154 u36 36),Z1289,Z1289⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨Z3210,(R Z6822 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4446,(R Z7669 u104 104),(R u15 Z622 15)⟩,⟨Z1479,(R Z5300 u84 84),Z1479,Z1479⟩,⟨(R u49 Z2522 49),(R Z6266 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3397,(R Z6941 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7216 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4791 u86 86),(R Z7849 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R Z5548 u36 36),Z1798,Z1798⟩,⟨(R u63 Z2811 63),Z6559,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u36 36),(R Z7305 u118 118),(R u65 Z233 65)⟩,⟨Z1086,(R Z5015 u36 36),Z1086,Z1086⟩,⟨(R u38 Z2032 38),(R Z5787 u36 36),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3018,(R Z6714 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4242 u84 84),(R Z7484 u118 118),(R u106 (R u74 Z492 74) 106)⟩,⟨(R u74 Z1324 74),(R (R Z5196 u84 84) u86 86),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u38 Z2350 38),(R Z6084 u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3247 63),(R Z6846 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4502,Z7693,(R Z693 u10 10)⟩,⟨Z1502,(R (R Z5329 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2539 113),Z6318,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,Z6982,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R Z7237 u82 82),(R u1 Z90 1)⟩,⟨Z934,Z4880,Z934,Z934⟩,⟨(R Z1867 u104 104),(R Z5611 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2873,Z6600,Z2873,Z2873⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4070,(R Z7351 u118 118),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),(R Z5069 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),Z5902,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z3112 124),(R Z6753 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u86 86),(R Z7612 u104 104),(R u15 Z531 15)⟩,⟨Z1381,(R Z5229 u84 84),Z1381,Z1381⟩,⟨Z2384,(R Z6188 u82 82),Z2384,Z2384⟩,⟨Z3264,Z6878,Z3264,Z3264⟩⟩,⟨⟨(R u74 Z715 74),(R Z4560 u36 36),(R Z7732 u118 118),(R u74 Z715 74)⟩,⟨Z1518,(R Z5359 u86 86),Z1518,Z1518⟩,⟨Z2594,Z6416,Z2594,Z2594⟩,⟨Z3538,(R Z7002 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z155,Z3823,(R (R Z7260 u82 82) u108 108),Z155⟩,⟨Z978,(R Z4934 u84 84),Z978,Z978⟩,⟨(R u38 Z1926 38),Z5701,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2943 113),(R (R Z6635 u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4136,(R Z7389 u108 108),Z349⟩,⟨Z1256,Z5111,Z1256,Z1256⟩,⟨Z2189,(R Z6004 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6776,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z584,Z4374,Z7640,Z584⟩,⟨Z1411,(R (R Z5260 u84 84) u96 96),Z1411,Z1411⟩,⟨Z2465,(R Z6218 u82 82),Z2465,Z2465⟩,⟨Z3323,(R (R Z6915 u82 82) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R Z7757 u118 118),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5393 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6474 u108 108),Z2647,Z2647⟩,⟨Z3594,(R Z7028 u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7190 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R Z4768 u84 84) u86 86),(R Z7819 u104 104),(R u15 Z767 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5528,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),Z6539,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3879,(R (R Z7286 u82 82) u108 108),(R Z193 u84 84)⟩,⟨Z1065,Z4975,Z1065,Z1065⟩,⟨Z1977,(R Z5762 u36 36),Z1977,Z1977⟩,⟨(R u124 Z2995 124),(R (R Z6684 u108 108) u118 118),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4206 u84 84),(R Z7451 u118 118),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1295,Z5169,Z1295,Z1295⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨Z3226,(R Z6827 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R Z7673 u108 108),(R u79 Z646 79)⟩,⟨Z1483,(R Z5306 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2527 113),Z6278,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,Z6970,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R (R Z7225 u82 82) u118 118),(R u1 Z39 1)⟩,⟨Z875,(R Z4816 u36 36),Z875,Z875⟩,⟨Z1809,Z5563,Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6564 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z4038,Z7332,Z244⟩,⟨Z1096,Z5032,Z1096,Z1096⟩,⟨Z2039,Z5829,Z2039,Z2039⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6721,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R Z4258 u86 86),(R Z7573 u108 108),(R u106 (R u74 Z498 74) 106)⟩,⟨(R u74 Z1333 74),(R (R Z5202 u84 84) u86 86),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u38 Z2357 38),Z6091,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3251 127),(R Z6856 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z697 u10 10),(R (R Z4516 u36 36) u96 96),Z7708,(R Z697 u10 10)⟩,⟨Z1506,(R Z5336 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2543 49),Z6328,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z6989,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R (R Z7241 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨Z1871,Z5643,Z1871,Z1871⟩,⟨(R Z2883 u24 24),(R Z6610 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4084 u36 36),(R Z7357 u108 108),(R u15 Z308 15)⟩,⟨Z1181,(R Z5075 u86 86),Z1181,Z1181⟩,⟨Z2135,(R Z5962 u82 82),Z2135,Z2135⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6757 u82 82) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4322,(R (R Z7616 u104 104) u118 118),(R u79 Z545 79)⟩,⟨Z1392,(R Z5234 u84 84),Z1392,Z1392⟩,⟨(R u106 Z2393 106),(R Z6194 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3272 63),(R Z6901 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4574 u36 36),(R Z7741 u104 104),(R u15 Z726 15)⟩,⟨Z1525,(R (R Z5365 u86 86) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2608 49),Z6428,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3553,Z7010,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3830,(R (R Z7265 u82 82) u104 104),(R Z164 u36 36)⟩,⟨Z985,(R Z4939 u86 86),Z985,Z985⟩,⟨(R u38 Z1930 38),(R (R Z5709 u36 36) u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2953 113),(R (R Z6646 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,Z4144,Z7422,Z375⟩,⟨Z1262,Z5130,Z1262,Z1262⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6783,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u10 10),Z4390,(R Z7645 u104 104),(R Z589 u10 10)⟩,⟨(R u124 Z1424 124),(R (R Z5265 u84 84) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2479,(R (R Z6227 u82 82) u118 118),Z2479,Z2479⟩,⟨Z3327,Z6922,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R Z7768 u118 118),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5404 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6490,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3613,(R Z7034 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7177 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4718,(R Z7792 u118 118),(R u79 Z755 79)⟩,⟨(R Z1630 u24 24),(R Z5414 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u124 Z2684 124),Z6503,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z174,Z3847,(R (R Z7272 u82 82) u104 104),Z174⟩,⟨(R Z996 u24 24),(R Z4946 u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u38 Z1935 38),(R (R Z5716 u36 36) u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2965,(R Z6655 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z380,Z4168,Z7431,Z380⟩,⟨Z1274,(R Z5140 u96 96),Z1274,Z1274⟩,⟨(R Z2238 u108 108),(R Z6034 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3196,(R Z6791 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z599,Z4407,(R Z7655 u108 108),Z599⟩,⟨Z1452,(R (R Z5273 u36 36) u84 84),Z1452,Z1452⟩,⟨(R (R Z2505 u104 104) u108 108),Z6252,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3357,(R Z6930 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,(R (R Z7195 u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),(R Z4778 u84 84),(R Z7827 u104 104),(R u79 Z789 79)⟩,⟨Z1782,(R Z5537 u96 96),Z1782,Z1782⟩,⟨(R u38 Z2767 38),Z6546,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3978,Z7295,(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R Z4992 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,(R Z5776 u36 36),Z2016,Z2016⟩,⟨(R u124 Z3004 124),(R Z6695 u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4222 u84 84),(R Z7466 u118 118),(R u65 Z447 65)⟩,⟨Z1306,Z5186,Z1306,Z1306⟩,⟨Z2341,(R Z6075 u104 104),Z2341,Z2341⟩,⟨(R u63 Z3234 63),Z6835,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4476 u36 36),(R Z7681 u108 108),(R u79 Z658 79)⟩,⟨Z1494,(R Z5314 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R Z6287 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z6975 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3739,(R Z7230 u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨Z886,(R Z4862 u36 36),Z886,Z886⟩,⟨Z1817,Z5577,Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R Z6576 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4056 u84 84),Z7340,(R u38 Z267 38)⟩,⟨Z1129,Z5053,Z1129,Z1129⟩,⟨Z2050,Z5854,Z2050,Z2050⟩,⟨(R u127 Z3062 127),Z6727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4272 u86 86) u96 96),(R Z7583 u108 108),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1364,(R (R Z5212 u36 36) u84 84),Z1364,Z1364⟩,⟨(R u38 Z2368 38),Z6100,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z6865 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R Z4536 u96 96),(R Z7717 u104 104),Z706⟩,⟨Z1511,(R (R Z5342 u36 36) u86 86),Z1511,Z1511⟩,⟨(R u49 Z2549 49),(R Z6344 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3519,Z6995,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7247 u82 82),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),(R (R Z4921 u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1917,(R Z5660 u96 96),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u118 118),Z6620,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4108,(R Z7375 u118 118),(R u79 Z334 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5082 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5986,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3127 63),(R Z6763 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4338,Z7629,(R u79 Z557 79)⟩,⟨Z1397,(R Z5244 u84 84),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6206 u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6907 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4626,(R Z7746 u118 118),(R u15 Z734 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5374 u36 36) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6444 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z7016 u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R (R Z7181 u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R Z4734 u84 84),(R (R Z7801 u104 104) u118 118),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5469 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6516 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z182,Z3861,(R (R (R Z7276 u82 82) u104 104) u118 118),Z182⟩,⟨Z1038,(R Z4951 u86 86),Z1038,Z1038⟩,⟨(R u38 Z1939 38),(R Z5729 u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2987 u60 60),(R Z6668 u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4176,(R Z7437 u104 104),(R u88 Z391 88)⟩,⟨Z1286,(R Z5149 u36 36),Z1286,Z1286⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z6042,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨Z3201,Z6817,Z3201,Z3201⟩⟩,⟨⟨(R Z616 u108 108),(R Z4426 u96 96),(R Z7665 u118 118),(R Z616 u108 108)⟩,⟨Z1470,(R Z5289 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6260,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z6937,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R (R Z7200 u82 82) u118 118),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4785 u86 86),(R Z7831 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5543 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,(R Z6552 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z4002,(R Z7300 u104 104),(R u65 Z226 65)⟩,⟨Z1083,(R Z5009 u96 96),Z1083,Z1083⟩,⟨(R Z2027 u104 104),(R Z5782 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3008 106),(R Z6704 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4238 u84 84),(R (R Z7472 u104 104) u118 118),(R u74 Z486 74)⟩,⟨(R u74 Z1317 74),(R (R Z5193 u84 84) u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z6840,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4494,Z7689,Z671⟩,⟨Z1499,(R Z5323 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6310,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,Z6979,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3759,(R Z7234 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨Z917,(R Z4867 u36 36),Z917,Z917⟩,⟨Z1860,(R (R Z5598 u36 36) u96 96),Z1860,Z1860⟩,⟨Z2855,Z6591,Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),Z4066,(R Z7348 u108 108),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z5063 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),Z5865,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u124 Z3106 124),(R Z6749 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4290 u86 86),(R Z7598 u104 104),(R u15 Z518 15)⟩,⟨Z1371,(R (R Z5224 u84 84) u96 96),Z1371,Z1371⟩,⟨Z2378,(R Z6182 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3260 127),(R Z6872 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4544 u96 96),Z7727,(R u74 Z710 74)⟩,⟨Z1515,(R (R Z5352 u86 86) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2570 113),Z6408,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3528,(R Z6999 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3811,(R (R Z7252 u82 82) u108 108),Z139⟩,⟨Z972,(R (R Z4927 u36 36) u84 84),Z972,Z972⟩,⟨(R Z1922 u102 102),Z5683,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6631 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4125 u86 86),(R Z7380 u104 104),(R u79 Z343 79)⟩,⟨Z1236,(R Z5087 u86 86),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5992,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3152 127),(R Z6772 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z574,Z4358,(R Z7636 u104 104),Z574⟩,⟨Z1405,(R Z5255 u84 84),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z6912 u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4638,(R Z7751 u104 104),(R u79 Z743 79)⟩,⟨(R Z1551 u86 86),(R (R Z5379 u36 36) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2635 113),Z6460,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,(R (R Z7020 u104 104) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7186 u82 82) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4751 u84 84),(R Z7813 u118 118),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5515,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6532,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3874,(R (R Z7283 u82 82) u108 108),(R Z190 u84 84)⟩,⟨Z1048,(R Z4969 u36 36),Z1048,Z1048⟩,⟨(R u38 Z1943 38),(R Z5747 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z6678 u108 108),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z406,(R Z4194 u84 84),(R Z7446 u104 104),Z406⟩,⟨Z1290,(R Z5156 u36 36),Z1290,Z1290⟩,⟨Z2300,Z6058,Z2300,Z2300⟩,⟨Z3222,(R Z6824 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z630 15),Z4448,(R Z7670 u104 104),(R u15 Z630 15)⟩,⟨Z1480,(R Z5302 u84 84),Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6268 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z6943,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7219 u82 82),Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5550 u36 36),Z1799,Z1799⟩,⟨(R u63 Z2814 63),Z6560,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4018,Z7321,(R u65 Z237 65)⟩,⟨Z1093,(R Z5017 u36 36),Z1093,Z1093⟩,⟨(R u38 Z2033 38),Z5824,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3037 63),Z6715,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4250 u84 84),(R Z7486 u118 118),(R u106 (R u74 Z495 74) 106)⟩,⟨(R u74 Z1326 74),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2351,Z6086,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z6849 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4510,Z7694,(R Z694 u10 10)⟩,⟨Z1503,(R (R Z5330 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6319,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z6984,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7238 u82 82),(R u1 Z91 1)⟩,⟨Z935,Z4889,Z935,Z935⟩,⟨(R Z1868 u108 108),(R Z5613 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2880,(R Z6603 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4074,Z7352,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1161 88),(R Z5072 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2115 106),Z5915,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 Z3115 124),(R Z6754 u82 82),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4302 u86 86),(R (R Z7613 u104 104) u108 108),(R u79 Z539 79)⟩,⟨Z1388,(R Z5230 u84 84),Z1388,Z1388⟩,⟨(R u106 Z2386 106),(R Z6190 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3266 63),(R Z6879 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4566 u36 36),Z7733,(R u74 Z716 74)⟩,⟨Z1519,(R Z5360 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7006,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z158,Z3826,(R Z7261 u82 82),Z158⟩,⟨Z979,(R Z4936 u84 84),Z979,Z979⟩,⟨(R u38 Z1927 38),Z5702,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2946 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4138,(R (R Z7390 u108 108) u118 118),Z353⟩,⟨Z1257,Z5114,Z1257,Z1257⟩,⟨Z2191,Z6008,Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z6777 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z585,(R Z4378 u96 96),(R Z7641 u118 118),Z585⟩,⟨(R Z1418 u60 60),(R (R Z5262 u84 84) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2476,(R Z6219 u82 82),Z2476,Z2476⟩,⟨Z3324,(R Z6916 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R (R Z7761 u108 108) u118 118),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6476 u108 108),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3595,(R (R Z7029 u108 108) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7191 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4770 u84 84),(R Z7822 u104 104),(R u15 Z768 15)⟩,⟨(R u106 Z1752 106),Z5531,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2744 113),Z6540,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3880,(R Z7287 u82 82),Z194⟩,⟨Z1069,Z4976,Z1069,Z1069⟩,⟨Z1978,(R Z5764 u36 36),Z1978,Z1978⟩,⟨(R u106 Z2997 106),(R Z6686 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4210 u84 84) u96 96),Z7452,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1297,Z5178,Z1297,Z1297⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨(R Z3227 u118 118),Z6828,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,(R Z7676 u118 118),(R u79 Z647 79)⟩,⟨Z1490,(R Z5307 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6280,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z6971,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R Z7226 u82 82),(R u1 Z41 1)⟩,⟨Z876,Z4818,Z876,Z876⟩,⟨Z1812,Z5572,Z1812,Z1812⟩,⟨(R u127 Z2837 127),Z6566,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z4046,Z7333,Z247⟩,⟨(R Z1097 u24 24),Z5033,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2040,Z5831,Z2040,Z2040⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6722,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R Z4259 u86 86),Z7574,(R u106 (R u74 Z500 74) 106)⟩,⟨(R Z1336 u82 82),(R (R Z5203 u84 84) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2358,Z6092,Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z6858 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4522 u96 96),(R Z7710 u118 118),(R u74 Z702 74)⟩,⟨Z1507,(R Z5337 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2544 49),(R Z6330 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z6990 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R (R Z7243 u82 82) u108 108),(R u65 Z116 65)⟩,⟨Z941,(R Z4905 u86 86),Z941,Z941⟩,⟨(R u38 Z1873 38),Z5647,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2884 u24 24),(R Z6612 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4098,(R Z7360 u118 118),(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),(R Z5076 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2167 106),(R Z5964 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z6759 u82 82) u108 108),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4326 u96 96),(R Z7617 u104 104),(R u79 Z550 79)⟩,⟨Z1393,(R Z5235 u84 84),Z1393,Z1393⟩,⟨(R Z2398 u102 102),(R Z6196 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3273 63),(R Z6902 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4576 u36 36),Z7742,(R u15 Z727 15)⟩,⟨Z1532,(R (R Z5367 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2610 49),(R Z6430 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R Z7011 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3831,(R (R Z7267 u82 82) u108 108),(R Z165 u36 36)⟩,⟨Z986,(R Z4940 u86 86),Z986,Z986⟩,⟨(R u38 Z1931 38),(R (R Z5711 u36 36) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2955 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4146 u96 96),Z7423,(R Z376 u24 24)⟩,⟨Z1264,Z5134,Z1264,Z1264⟩,⟨Z2230,(R Z6022 u118 118),Z2230,Z2230⟩,⟨Z3175,Z6784,Z3175,Z3175⟩⟩,⟨⟨Z590,Z4398,(R Z7647 u108 108),Z590⟩,⟨(R u124 Z1430 124),(R (R Z5267 u84 84) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6228 u82 82) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3328,Z6923,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4696,(R Z7774 u118 118),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5405 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6492,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3614,(R Z7036 u118 118),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7178 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4720,(R Z7794 u118 118),(R u79 Z757 79)⟩,⟨(R Z1631 u24 24),(R Z5416 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2685,(R Z6507 u104 104),Z2685,Z2685⟩⟩,⟨⟨Z176,Z3848,(R (R (R Z7273 u82 82) u104 104) u108 108),Z176⟩,⟨Z1023,(R Z4947 u86 86),Z1023,Z1023⟩,⟨(R u38 Z1936 38),(R Z5726 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2972,Z6659,Z2972,Z2972⟩⟩,⟨⟨(R u88 Z382 88),Z4170,(R Z7432 u118 118),(R u88 Z382 88)⟩,⟨Z1282,(R Z5144 u96 96),Z1282,Z1282⟩,⟨(R Z2240 u108 108),(R Z6036 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z6806,Z3197,Z3197⟩⟩,⟨⟨(R u74 Z602 74),Z4408,(R Z7658 u118 118),(R u74 Z602 74)⟩,⟨Z1455,(R (R Z5274 u36 36) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2509 49),Z6254,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6934,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R (R Z7197 u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z791 79),(R Z4780 u84 84),(R (R Z7828 u104 104) u118 118),(R u79 Z791 79)⟩,⟨(R Z1786 u36 36),(R Z5538 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,Z6547,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),(R Z3982 u84 84),Z7296,(R u1 Z213 1)⟩,⟨Z1075,Z4998,Z1075,Z1075⟩,⟨Z2019,(R Z5778 u36 36),Z2019,Z2019⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z6696 u118 118),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4230 u84 84),(R (R Z7469 u104 104) u108 108),(R u65 Z449 65)⟩,⟨(R Z1311 u10 10),Z5187,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2342,(R Z6076 u104 104),Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z6836,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,(R Z7683 u118 118),(R u79 Z659 79)⟩,⟨Z1495,(R Z5315 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z6288 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z6976,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R (R Z7231 u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z887,(R Z4863 u36 36),Z887,Z887⟩,⟨Z1847,Z5581,Z1847,Z1847⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,(R Z4058 u86 86),(R Z7341 u118 118),Z268⟩,⟨Z1141,(R (R Z5057 u84 84) u86 86),Z1141,Z1141⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R Z4274 u36 36) u86 86),Z7587,(R u106 (R u74 Z505 74) 106)⟩,⟨Z1366,(R Z5218 u84 84),Z1366,Z1366⟩,⟨(R Z2371 u42 42),(R Z6172 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3257 127),(R Z6866 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,(R Z4538 u96 96),(R Z7724 u108 108),Z707⟩,⟨Z1512,(R Z5346 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2550 49),Z6348,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3521,(R Z6996 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z7248 u82 82),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),(R Z4923 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5662 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R Z6622 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R Z7377 u104 104),(R u79 Z335 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5083 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5988,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3128 63),Z6764,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4346,Z7631,Z562⟩,⟨Z1399,(R (R Z5247 u84 84) u96 96),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6207 u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6908 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4630,(R Z7748 u104 104),(R u15 Z735 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5376 u36 36) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3581,(R (R Z7017 u104 104) u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R (R Z7183 u82 82) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4735 u86 86),(R Z7806 u118 118),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6519,Z2700,Z2700⟩⟩,⟨⟨Z185,Z3866,(R (R Z7277 u82 82) u104 104),Z185⟩,⟨Z1044,(R Z4956 u36 36),Z1044,Z1044⟩,⟨(R u38 Z1940 38),(R Z5738 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2988 u42 42) u60 60),Z6672,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z393 88),Z4186,(R Z7439 u108 108),(R u88 Z393 88)⟩,⟨Z1287,(R Z5152 u36 36),Z1287,Z1287⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6050,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨Z3202,Z6818,Z3202,Z3202⟩⟩,⟨⟨Z618,(R Z4430 u36 36),(R Z7667 u104 104),Z618⟩,⟨Z1471,(R Z5291 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6262,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,Z6938,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R Z7201 u82 82),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4788 u86 86) u96 96),(R (R Z7832 u104 104) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R Z5545 u36 36),Z1796,Z1796⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),(R Z4006 u96 96),(R Z7302 u108 108),(R u65 Z227 65)⟩,⟨Z1084,(R Z5011 u96 96),Z1084,Z1084⟩,⟨(R Z2028 u104 104),(R Z5783 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6711 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R Z4239 u84 84),(R Z7473 u104 104),(R u106 (R u74 Z489 74) 106)⟩,⟨(R u74 Z1320 74),(R (R Z5194 u84 84) u86 86),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2347,(R Z6082 u108 108),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6841 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4498,(R Z7690 u104 104),Z691⟩,⟨Z1500,(R Z5327 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z6980 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7235 u82 82),Z88⟩,⟨Z922,Z4878,Z922,Z922⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5604 u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2859,(R Z6595 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z4067,Z7349,(R Z295 u102 102)⟩,⟨(R u88 Z1156 88),(R Z5067 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),Z5867,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 Z3108 124),(R Z6751 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4294 u86 86),Z7604,(R u15 Z519 15)⟩,⟨Z1375,(R (R Z5225 u36 36) u84 84),Z1375,Z1375⟩,⟨(R u106 Z2380 106),(R Z6184 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3261 127),(R Z6875 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,(R Z4550 u96 96),(R Z7728 u118 118),Z711⟩,⟨Z1516,(R (R Z5353 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2575 113),Z6410,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,Z7000,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3813,(R (R Z7255 u82 82) u118 118),Z141⟩,⟨Z973,(R Z4932 u84 84),Z973,Z973⟩,⟨Z1923,Z5694,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6632 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4126 u86 86),(R (R Z7381 u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1238,Z5103,Z1238,Z1238⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5996,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3153 127),(R Z6774 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z582,Z4366,(R Z7638 u108 108),Z582⟩,⟨Z1406,(R Z5257 u84 84),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z6913 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R (R Z7752 u104 104) u118 118),(R u79 Z744 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5381 u36 36) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6466 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,(R Z7021 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7187 u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z4752 u86 86),(R Z7815 u118 118),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5517,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3875,(R (R Z7284 u82 82) u108 108),(R Z191 u84 84)⟩,⟨Z1063,Z4971,Z1063,Z1063⟩,⟨(R u38 Z1944 38),(R Z5749 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u124 Z2992 124),(R (R Z6682 u108 108) u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4198 u84 84),(R Z7448 u108 108),(R u1 Z424 1)⟩,⟨Z1292,Z5167,Z1292,Z1292⟩,⟨Z2318,Z6060,Z2318,Z2318⟩,⟨(R Z3224 u118 118),Z6825,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4450,(R (R Z7671 u104 104) u118 118),(R u15 Z634 15)⟩,⟨Z1481,(R Z5303 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6272,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R Z6944 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R (R Z7220 u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4796 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,Z5560,Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R Z6562 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4032,(R Z7325 u104 104),(R u65 Z238 65)⟩,⟨Z1094,(R Z5018 u36 36),Z1094,Z1094⟩,⟨(R u38 Z2034 38),Z5825,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6716,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4252 u84 84),Z7567,(R u74 Z496 74)⟩,⟨Z1327,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1327,Z1327⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z6851 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4512,(R Z7695 u118 118),Z695⟩,⟨Z1504,(R Z5332 u86 86),Z1504,Z1504⟩,⟨Z2541,Z6320,Z2541,Z2541⟩,⟨Z3496,(R Z6985 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7239 u82 82),(R u1 Z92 1)⟩,⟨Z938,Z4890,Z938,Z938⟩,⟨(R (R Z1869 u104 104) u108 108),Z5628,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R Z6604 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4078 u96 96),Z7354,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R Z5073 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2116 106),(R Z5947 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6755 u82 82),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4310 u86 86),(R Z7614 u104 104),(R u79 Z543 79)⟩,⟨Z1389,(R Z5231 u84 84),Z1389,Z1389⟩,⟨(R u106 Z2387 106),(R Z6191 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3267 63),(R Z6881 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,(R Z4568 u36 36),(R Z7734 u104 104),Z717⟩,⟨Z1520,(R Z5362 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2598 49),(R Z6423 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z7007 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z162,Z3827,(R Z7262 u82 82),Z162⟩,⟨Z980,(R Z4937 u86 86),Z980,Z980⟩,⟨(R u38 Z1928 38),Z5704,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2947 113),(R Z6639 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,Z4140,Z7392,Z366⟩,⟨Z1259,(R Z5127 u96 96),Z1259,Z1259⟩,⟨Z2212,(R Z6011 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z6781,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4380 u96 96),Z7642,(R Z586 u10 10)⟩,⟨(R Z1420 u60 60),(R (R Z5263 u84 84) u96 96),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2477,(R Z6220 u82 82),Z2477,Z2477⟩,⟨Z3325,Z6917,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R Z7764 u118 118),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5396 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u36 36),(R Z6487 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3598,Z7031,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7192 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R (R Z4773 u84 84) u96 96),(R (R Z7824 u104 104) u108 108),(R u79 Z785 79)⟩,⟨(R u106 Z1753 106),(R (R Z5532 u36 36) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2745 113),(R Z6541 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R (R Z7288 u82 82) u118 118),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),Z4978,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2001,(R Z5765 u36 36),Z2001,Z2001⟩,⟨(R u106 Z3001 106),(R Z6688 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4212 u84 84) u96 96),Z7458,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1299,Z5179,Z1299,Z1299⟩,⟨Z2330,Z6068,Z2330,Z2330⟩,⟨(R Z3228 u118 118),Z6829,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4468,(R Z7678 u108 108),(R u79 Z648 79)⟩,⟨Z1491,(R Z5309 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6283,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z6972,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7227 u82 82),(R u1 Z42 1)⟩,⟨Z877,Z4823,Z877,Z877⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨(R u127 Z2840 127),Z6567,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z4048,(R Z7336 u104 104),Z261⟩,⟨(R Z1098 u24 24),Z5042,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u38 Z2044 38),Z5832,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3056 127),Z6723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z4262 u86 86),(R Z7576 u118 118),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1341,(R (R Z5204 u84 84) u86 86),Z1341,Z1341⟩,⟨(R u38 Z2362 38),(R Z6094 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),(R Z6861 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4524 u96 96),(R Z7714 u104 104),(R u74 Z703 74)⟩,⟨Z1508,(R Z5339 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R Z6332 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,Z6992,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R Z7244 u82 82),(R u65 Z117 65)⟩,⟨Z960,(R Z4910 u96 96),Z960,Z960⟩,⟨Z1911,(R (R Z5653 u36 36) u96 96),Z1911,Z1911⟩,⟨(R Z2885 u24 24),Z6615,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4100,(R Z7363 u104 104),(R u15 Z320 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5077 u86 86) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2168 106),Z5968,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6760 u82 82),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4328 u96 96),Z7622,(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5236 u84 84) u96 96),Z1394,Z1394⟩,⟨Z2401,(R Z6200 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z6904 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4578 u36 36),(R Z7743 u108 108),(R u15 Z728 15)⟩,⟨Z1533,(R (R Z5369 u86 86) u96 96),Z1533,Z1533⟩,⟨(R u113 Z2621 113),(R Z6432 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3566,Z7012,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3832,(R Z7269 u82 82),(R Z166 u36 36)⟩,⟨Z990,(R (R Z4941 u86 86) u96 96),Z990,Z990⟩,⟨(R u38 Z1932 38),(R (R Z5712 u36 36) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2956 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4148 u96 96),Z7424,(R Z377 u24 24)⟩,⟨Z1265,Z5135,Z1265,Z1265⟩,⟨Z2235,(R Z6023 u118 118),Z2235,Z2235⟩,⟨Z3177,Z6785,Z3177,Z3177⟩⟩,⟨⟨(R Z591 u10 10),Z4399,Z7648,(R Z591 u10 10)⟩,⟨(R u124 Z1436 124),(R (R Z5269 u36 36) u84 84),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6230 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3351,(R Z6925 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4700,(R (R Z7777 u104 104) u108 108),(R u79 Z752 79)⟩,⟨(R Z1627 u24 24),(R Z5407 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u124 Z2678 124),Z6494,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3615,(R Z7173 u82 82),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7179 u82 82),(R u1 Z6 1)⟩,⟨Z758,Z4726,(R Z7799 u104 104),Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5419,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2687 124),Z6512,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨Z178,Z3849,(R (R Z7274 u82 82) u104 104),Z178⟩,⟨Z1025,(R Z4948 u86 86),Z1025,Z1025⟩,⟨(R u38 Z1937 38),(R Z5727 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2983,Z6663,Z2983,Z2983⟩⟩,⟨⟨(R u88 Z385 88),Z4172,Z7434,(R u88 Z385 88)⟩,⟨Z1283,(R Z5145 u96 96),Z1283,Z1283⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨Z3199,(R Z6811 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u74 Z603 74),Z4420,(R Z7660 u104 104),(R u74 Z603 74)⟩,⟨Z1464,(R (R Z5276 u36 36) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6255,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R Z7198 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4781 u84 84),(R Z7829 u104 104),(R u79 Z793 79)⟩,⟨(R Z1787 u36 36),(R Z5539 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2769 38),Z6548,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u86 86),Z7297,(R u65 Z221 65)⟩,⟨Z1081,(R (R Z5002 u36 36) u96 96),Z1081,Z1081⟩,⟨(R Z2024 u104 104),(R Z5779 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3006 124),Z6699,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4234 u84 84),(R Z7470 u104 104),(R u65 Z450 65)⟩,⟨(R Z1314 u10 10),Z5189,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2343,Z6078,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z6837 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4490,(R Z7685 u118 118),(R u79 Z660 79)⟩,⟨Z1496,(R (R Z5316 u86 86) u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6292,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z6977 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3756,(R Z7232 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z888,(R Z4864 u36 36),Z888,Z888⟩,⟨Z1848,Z5583,Z1848,Z1848⟩,⟨(R u127 Z2850 127),(R Z6583 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,(R Z4060 u86 86),Z7343,Z275⟩,⟨Z1142,(R Z5061 u84 84),Z1142,Z1142⟩,⟨(R Z2104 u42 42),Z5857,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 Z3099 124),(R Z6729 u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4276 u36 36) u86 86),(R Z7590 u104 104),(R u74 Z506 74)⟩,⟨Z1369,(R Z5222 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2375 106),(R Z6174 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3258 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4540 u96 96),(R (R Z7725 u108 108) u118 118),(R u74 Z708 74)⟩,⟨Z1513,(R Z5348 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2551 49),Z6402,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,Z6997,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7249 u82 82),(R u65 Z129 65)⟩,⟨(R Z967 u84 84),(R Z4924 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5668 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6623 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u84 84),(R (R Z7378 u104 104) u108 108),(R u79 Z340 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5084 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2179 106),Z5990,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3140 63),Z6767,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,Z4350,(R Z7632 u118 118),Z565⟩,⟨Z1400,(R (R Z5248 u36 36) u84 84),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6208 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6909 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R (R Z7749 u104 104) u108 108),(R u15 Z741 15)⟩,⟨(R Z1549 u96 96),(R (R Z5377 u36 36) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,(R Z7018 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R Z7184 u82 82),(R u1 Z14 1)⟩,⟨(R u15 Z762 15),(R Z4741 u36 36),(R (R Z7810 u108 108) u118 118),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5509,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6526 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3868,(R (R Z7278 u82 82) u108 108),(R Z188 u84 84)⟩,⟨Z1045,Z4966,Z1045,Z1045⟩,⟨(R u38 Z1941 38),(R Z5742 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6674 u108 108),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u88 Z396 88),Z4188,Z7441,(R u88 Z396 88)⟩,⟨Z1288,(R Z5153 u36 36),Z1288,Z1288⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z6052,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨Z3203,Z6819,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4432 u36 36),(R (R Z7668 u104 104) u108 108),(R u15 Z621 15)⟩,⟨Z1478,(R Z5299 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z6939 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z7215 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4789 u36 36) u86 86),(R (R Z7848 u108 108) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,(R Z5547 u36 36),Z1797,Z1797⟩,⟨(R u63 Z2808 63),Z6556,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4008 u96 96),Z7304,(R u65 Z232 65)⟩,⟨Z1085,(R Z5013 u36 36),Z1085,Z1085⟩,⟨Z2029,(R Z5785 u36 36),Z2029,Z2029⟩,⟨(R u106 Z3011 106),(R Z6712 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4240 u84 84),(R (R Z7481 u108 108) u118 118),(R u74 Z491 74)⟩,⟨Z1321,(R (R Z5195 u84 84) u86 86),Z1321,Z1321⟩,⟨Z2348,(R Z6083 u108 108),Z2348,Z2348⟩,⟨(R u63 Z3244 63),(R Z6843 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4500,(R Z7692 u108 108),(R Z692 u10 10)⟩,⟨Z1501,(R Z5328 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2538 113),Z6316,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z6981,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R (R Z7236 u82 82) u118 118),(R u1 Z89 1)⟩,⟨Z926,Z4879,Z926,Z926⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5607 u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2871,(R Z6596 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4068,Z7350,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z5068 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2112 106),Z5870,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u124 Z3110 124),(R Z6752 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4298 u86 86),Z7611,(R u15 Z524 15)⟩,⟨Z1376,(R Z5227 u84 84),Z1376,Z1376⟩,⟨(R u106 Z2381 106),(R Z6186 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3263 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4552 u96 96),(R Z7730 u118 118),(R u74 Z714 74)⟩,⟨Z1517,(R Z5355 u86 86),Z1517,Z1517⟩,⟨(R (R Z2593 u82 82) u118 118),Z6412,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3536,Z7001,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z152,Z3814,(R (R Z7258 u82 82) u104 104),Z152⟩,⟨Z974,(R Z4933 u84 84),Z974,Z974⟩,⟨(R u38 Z1925 38),Z5699,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2940 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4127 u86 86),(R Z7382 u104 104),(R u79 Z346 79)⟩,⟨Z1247,(R Z5104 u96 96),Z1247,Z1247⟩,⟨(R (R u106 Z2183 106) u108 108),Z5999,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3154 127),Z6775,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z583,Z4370,Z7639,Z583⟩,⟨Z1408,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1408,Z1408⟩,⟨Z2454,(R (R Z6216 u82 82) u108 108),Z2454,Z2454⟩,⟨Z3320,(R Z6914 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R Z7753 u104 104),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5391 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3593,(R Z7025 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7189 u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4754,(R (R Z7818 u104 104) u108 108),(R u15 Z766 15)⟩,⟨Z1712,(R Z5521 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3878,(R (R (R Z7285 u82 82) u108 108) u118 118),(R Z192 u84 84)⟩,⟨Z1064,Z4973,Z1064,Z1064⟩,⟨(R u38 Z1948 38),(R Z5751 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z6683 u108 108) u118 118),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4202 u84 84),Z7449,(R u1 Z426 1)⟩,⟨Z1293,Z5168,Z1293,Z1293⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨(R Z3225 u118 118),Z6826,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4454,(R Z7672 u104 104),(R u79 Z645 79)⟩,⟨Z1482,(R Z5304 u84 84),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6276 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R Z6964 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R (R Z7222 u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4798 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5562,Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6563 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7331,(R u65 Z239 65)⟩,⟨Z1095,(R Z5020 u36 36),Z1095,Z1095⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6719,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4254 u86 86),(R Z7571 u104 104),(R u74 Z497 74)⟩,⟨(R u74 Z1330 74),(R (R Z5200 u84 84) u86 86),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u38 Z2356 38),Z6088,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3250 127),(R Z6854 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4514 u36 36) u96 96),(R Z7703 u118 118),(R Z696 u10 10)⟩,⟨Z1505,(R Z5334 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2542 49),(R Z6322 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z6987 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7240 u82 82),(R u1 Z104 1)⟩,⟨Z939,Z4898,Z939,Z939⟩,⟨(R (R Z1870 u104 104) u108 108),Z5639,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2882 u24 24),Z6608,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z300,(R Z4080 u96 96),(R Z7355 u104 104),Z300⟩,⟨(R u88 Z1165 88),(R Z5074 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z5956,Z2121,Z2121⟩,⟨(R u124 Z3119 124),(R Z6756 u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4314,(R Z7615 u104 104),(R u79 Z544 79)⟩,⟨Z1390,(R Z5232 u84 84),Z1390,Z1390⟩,⟨Z2390,(R Z6192 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R Z6883 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z721,(R Z4572 u36 36),(R Z7739 u118 118),Z721⟩,⟨Z1522,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1522,Z1522⟩,⟨(R u49 Z2606 49),(R Z6424 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3543,(R Z7009 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3829,(R (R Z7263 u82 82) u118 118),(R Z163 u36 36)⟩,⟨Z984,(R Z4938 u86 86),Z984,Z984⟩,⟨(R u38 Z1929 38),Z5706,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2952 113),(R Z6640 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4142,(R Z7395 u118 118),(R Z374 u24 24)⟩,⟨Z1260,(R Z5128 u36 36),Z1260,Z1260⟩,⟨Z2215,(R Z6012 u108 108),Z2215,Z2215⟩,⟨(R u127 Z3165 127),Z6782,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4384 u36 36),Z7644,(R Z588 u10 10)⟩,⟨Z1423,(R (R Z5264 u84 84) u96 96),Z1423,Z1423⟩,⟨Z2478,(R (R Z6226 u82 82) u118 118),Z2478,Z2478⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R Z7766 u118 118),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5403 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6488 u118 118),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3602,(R Z7032 u118 118),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R Z7193 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4774 u36 36) u84 84),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z786 79)⟩,⟨(R Z1761 u102 102),(R Z5534 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2750 u118 118),(R Z6543 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R (R Z7290 u82 82) u118 118),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z4980 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2002,(R Z5774 u36 36),Z2002,Z2002⟩,⟨(R u124 Z3002 124),Z6691,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4214 u36 36) u84 84),(R Z7459 u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1301,Z5183,Z1301,Z1301⟩,⟨Z2338,Z6070,Z2338,Z2338⟩,⟨(R Z3229 u118 118),(R Z6832 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4470 u96 96),(R Z7679 u108 108),(R u79 Z656 79)⟩,⟨Z1492,(R Z5311 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6284,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z6973,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7228 u82 82),(R u1 Z45 1)⟩,⟨Z879,(R Z4828 u36 36),Z879,Z879⟩,⟨Z1814,Z5574,Z1814,Z1814⟩,⟨(R u127 Z2841 127),Z6568,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4050,(R Z7338 u108 108),(R u38 Z262 38)⟩,⟨(R Z1100 u24 24),Z5043,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2045 38),Z5834,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),(R Z6724 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4266 u86 86),Z7577,(R u74 Z502 74)⟩,⟨Z1343,(R (R Z5205 u84 84) u86 86),Z1343,Z1343⟩,⟨(R u38 Z2363 38),(R Z6095 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),(R Z6863 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4530 u96 96),(R Z7715 u104 104),(R u74 Z704 74)⟩,⟨Z1509,(R Z5340 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z6336,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z6993,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7245 u82 82),(R u65 Z118 65)⟩,⟨Z961,Z4917,Z961,Z961⟩,⟨Z1912,(R Z5655 u96 96),Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z6616,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4104,(R Z7368 u118 118),(R u79 Z328 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5078 u36 36) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5980,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u124 (R Z3123 u108 108) 124),(R Z6761 u82 82),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4330 u36 36),(R (R Z7625 u108 108) u118 118),(R u79 Z555 79)⟩,⟨Z1395,(R (R Z5237 u36 36) u84 84),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6905 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4580 u36 36),Z7744,(R u15 Z730 15)⟩,⟨Z1536,(R (R Z5370 u86 86) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R Z6442 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3572,Z7013,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3842,(R (R Z7270 u82 82) u118 118),(R Z167 u36 36)⟩,⟨(R Z992 u24 24),(R (R Z4942 u36 36) u86 86),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u38 Z1933 38),(R (R Z5713 u36 36) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2958 113),(R Z6651 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4152 u36 36),(R Z7427 u104 104),(R Z378 u24 24)⟩,⟨Z1268,Z5137,Z1268,Z1268⟩,⟨(R Z2236 u108 108),(R Z6024 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,(R Z6786 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u74 Z593 74),Z4400,(R Z7650 u118 118),(R u74 Z593 74)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5271 u36 36) u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2503 u108 108),(R Z6232 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,(R Z6927 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R Z7778 u104 104),(R u79 Z753 79)⟩,⟨(R Z1628 u24 24),(R Z5409 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2679,Z6496,Z2679,Z2679⟩,⟨Z3616,(R Z7175 u82 82),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36483 ok36483)
