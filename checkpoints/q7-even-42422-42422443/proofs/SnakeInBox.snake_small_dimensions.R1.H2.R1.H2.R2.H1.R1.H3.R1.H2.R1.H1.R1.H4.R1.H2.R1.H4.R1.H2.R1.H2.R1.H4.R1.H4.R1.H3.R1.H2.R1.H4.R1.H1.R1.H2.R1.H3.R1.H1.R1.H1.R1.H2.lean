import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 7231970434992514236436) (lf 57349)) (node (lf 6510092321) (lf 918813495263854608) (lf 6510092321) (lf 6510092321)) (node (lf 15637995657) (lf 837768495059386420) (lf 15637995657) (lf 15637995657)) (node (lf 16108044492) (lf 105015709941810) (lf 16108044492) (lf 16108044492))) (node (node (lf 9739988966106397196292) (lf 107214463729688) (lf 8560235096289913225252) (lf 9739988966106397196292)) (node (lf 1351112876580225060) (lf 8322285592) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 44535523155985) (lf 112158239801420) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528440393833) (lf 1098986069003329604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 102265520603180) (lf 8117414167024857743410) (lf 5570207763)) (node (lf 101716973625493) (lf 981870488727535644) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855819) (lf 1099000913752653832) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 9002749773083725561864) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 112163273048140) (lf 1044946171204337738) (lf 14698373275)) (node (lf 68723570860061) (lf 119854821228584) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 846774590507466764) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3277173) (lf 6567788577942053109796) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 85769960259608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233316286277107722) (lf 981883683135504436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 122608164470844) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 10939760664) (lf 1044936279760633894) (lf 11476885643)) (node (lf 1425552) (lf 85766202294300) (lf 1425552) (lf 1425552)) (node (lf 12470512453668972421186) (lf 1080977168320561230) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1130536563082215610) (lf 1044946171204460618) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 29138736029701) (lf 837765199141748782) (lf 1044938479991849020) (lf 29138736029701)) (node (lf 11437512784544503480342) (lf 6442811432) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725987057741) (lf 105015977410572) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178773) (lf 909828288926007304) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 119857706958938) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916332548252) (lf 98960341893164) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876133) (lf 1004413778584485924) (lf 1876133) (lf 1876133)) (node (lf 3162439) (lf 909830483788398604) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 6936777502612443775012) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 8053424152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 102262903668794) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255332435) (lf 134155385372788) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000834017453136398098436) (lf 927831143905607708) (lf 9003056034351061729318) (lf 81000834017453136398098436)) (node (lf 133602945179827) (lf 810733701276532764) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443400341) (lf 122606687084582) (lf 16443400341) (lf 16443400341)) (node (lf 1007711) (lf 1099000918718709842) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 107214464286772) (lf 120958627840080) (lf 3691192343)) (node (lf 12416630964) (lf 98962489376808) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 122610311200780) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 8560280116893024223240) (lf 3490079) (lf 3490079))) (node (node (lf 221207) (lf 702640709660016656) (lf 221207) (lf 221207)) (node (lf 581699) (lf 102262634922028) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 105015709843494) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 127550328799244) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 89619861864464) (lf 7453331372673524531236) (lf 4765048839)) (node (lf 32438747488267) (lf 981896874993221656) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028331806791) (lf 131948912230464) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867061) (lf 1004411581708681284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 10939269160) (lf 846770193803214890) (lf 1187857)) (node (lf 33538661720085) (lf 85769960554524) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104422856248672278) (lf 1004396184519131144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067569) (lf 1044909887320064008) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 112163272884288) (lf 1098981670956695612) (lf 1269787)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 1004406080929234964) (lf 843843) (lf 843843)) (node (lf 3440941) (lf 1044925280483049484) (lf 3440941) (lf 3440941))) (node (node (lf 1237135) (lf 79169132527632) (lf 1237135) (lf 1237135)) (node (lf 13758931077) (lf 112158508154924) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 1044957720237375526) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 9002758786880050085908) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 7748479269057321205780) (lf 90119)) (node (lf 303139) (lf 927820696129224720) (lf 303139) (lf 303139)) (node (lf 1908873) (lf 98964368523316) (lf 1908873) (lf 1908873)) (node (lf 7584211051) (lf 1004410480989077554) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731907719) (lf 112163272884248) (lf 828755801064947750) (lf 9731907719)) (node (lf 25841409253391) (lf 837755296490520604) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 981896877275037772) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693423836756623464) (lf 1004418178912763974) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10134659219) (lf 13086752812) (lf 7748515314347014651954) (lf 10134659219)) (node (lf 134702859460773) (lf 85770229252124) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675210) (lf 90166329114636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 113262784675918) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221912093) (lf 8322285608) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 1098976173398310924) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3424633) (lf 747687703466000420) (lf 1597579)) (node (lf 125356406513826) (lf 4295295000) (lf 125356406513826) (lf 125356406513826)) (node (lf 113813212455051) (lf 98964368982068) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856913489) (lf 108864470450246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740152582155) (lf 89620667007004) (lf 8117414160427787976742) (lf 24740152582155)) (node (lf 1466419) (lf 981870486713892892) (lf 1466419) (lf 1466419)) (node (lf 16309248211) (lf 8322285654) (lf 16309248211) (lf 16309248211)) (node (lf 68727329235005) (lf 122609640030288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182836931262867980292) (lf 981880387217866798) (lf 107764488208452) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 810743593928343592) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861196) (lf 122608700391436) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3375385) (lf 1098979473275912200) (lf 3375385) (lf 3375385))) (node (node (lf 121508719763613) (lf 131954482479200) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 981883680853491756) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1004418176631062564) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 1098981670956531724) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 9002812838871671652388) (lf 13221568645)) (node (lf 819750800901554310) (lf 98962489376792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140421) (lf 981896874993221696) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846332147) (lf 1004411581171810364) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 981891931620196380) (lf 9002812842170206535722) (lf 5301723147)) (node (lf 6863008549520194945170) (lf 837755296893321244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007237) (lf 122608700391487) (lf 2007237) (lf 2007237)) (node (lf 115457138689183988937637950) (lf 1099000919389798492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659591) (lf 107214598225974) (lf 1044956072177893468) (lf 5838659591)) (node (lf 1515702) (lf 918836583665713192) (lf 1515702) (lf 1515702)) (node (lf 70925010313297) (lf 134153237331980) (lf 70925010313297) (lf 70925010313297)) (node (lf 3227941) (lf 846758097832804364) (lf 3227941) (lf 3227941))) (node (node (lf 516119) (lf 702640715028725776) (lf 516119) (lf 516119)) (node (lf 1630403) (lf 5771886636) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 882810541465698342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342673) (lf 6125057704176870785044) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 8560136017098110894116) (lf 13355786375)) (node (lf 102816082649227) (lf 112158508154904) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556239) (lf 131948912312384) (lf 61028197556239) (lf 61028197556239)) (node (lf 13724936101522781798452) (lf 1004413780731969604) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 18143082815497) (lf 119857706909736) (lf 9002893906963499352106) (lf 18143082815497)) (node (lf 103916265447603) (lf 8043699236229295472668) (lf 103916265447603) (lf 103916265447603)) (node (lf 67626206978131) (lf 1004406080123928584) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658034785) (lf 8117233999950018412552) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107127827) (lf 13086933056) (lf 7453376426261984362564) (lf 6107127827)) (node (lf 9224227824150620029082) (lf 1080976068271767592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 1004411578487455764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 882796790993436684) (lf 3408175) (lf 3408175))) (node (node (lf 1826959) (lf 79173159059472) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 113258019799084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925323) (lf 122607895920682) (lf 1925323) (lf 1925323)) (node (lf 3539291) (lf 9002776801278559600660) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 9002893894868871446548) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 79172891050000) (lf 1351843) (lf 1351843)) (node (lf 58829174317131) (lf 918833286473154612) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 1004418177570586674) (lf 7449960527) (lf 7449960527))) (node (node (lf 2885787659) (lf 13086933016) (lf 828760199111524390) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 85767678656540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771788) (lf 112158508515404) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8389615675) (lf 1098987168514957382) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 119857706909740) (lf 9002920932959310135346) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 98959536521256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 105014769303564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 828755799051681800) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 119857706909782) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 810743593928343596) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258149) (lf 122607895871524) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 111063023042572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3187075) (lf 9002758795676143108132) (lf 872488965)) (node (lf 1368103) (lf 98959536521240) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 918836583665762362) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323209296) (lf 12819300432) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 42334217707533) (lf 878300893853155356) (lf 882796791798988838) (lf 42334217707533)) (node (lf 63225878470707) (lf 85770228826140) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728709) (lf 119855089713242) (lf 1728709) (lf 1728709)) (node (lf 14020102025499227422780) (lf 127558314950736) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12147925139) (lf 107214061633582) (lf 108863999836230) (lf 12147925139)) (node (lf 135801968418983) (lf 918829986595848232) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853197) (lf 122609103093772) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 8560136001704948105224) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939732) (lf 131954482577520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 98964368425004) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 1044957720103157796) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 1044942872669356044) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 107214597963811) (lf 909828290805055524) (lf 1105927)) (node (lf 8486322024707295297670) (lf 112155286831128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094493458500) (lf 112158508154944) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577880243) (lf 1004418178241675324) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 107212853674012) (lf 909828291207708714) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 8855274910680699322396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832672917) (lf 122609640030271) (lf 14832672917) (lf 14832672917)) (node (lf 2056431) (lf 738665108095467528) (lf 2056431) (lf 2056431))) (node (node (lf 100065692762246) (lf 927843788759089210) (lf 8117450201319434911804) (lf 100065692762246)) (node (lf 94905178124558541550665754) (lf 112155286831144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 860278798225293332) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162407) (lf 1098959680723648524) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 79169132494864) (lf 1319063) (lf 1319063)) (node (lf 1459221259950268482) (lf 8053588012) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 13282196226605860044840) (lf 1004413778718703654) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277139) (lf 7231862348601457147924) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 107212048400400) (lf 7748515306650433257508) (lf 13355901063)) (node (lf 1053944579064422562) (lf 119852807929880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 131949717749824) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 945863680263340100) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035389081661512728584) (lf 10939760680) (lf 9003001993354556440618) (lf 10035389081661512728584)) (node (lf 103915996995749) (lf 918820094212669468) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033349713947) (lf 1004411577682149384) (lf 50033349713947) (lf 50033349713947)) (node (lf 8657838145) (lf 6567779555349635563528) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 13087014976) (lf 990899676335702084) (lf 10537361555)) (node (lf 35738222026805) (lf 981897974504865832) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 122605479264276) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 1044926379994693644) (lf 3326259) (lf 3326259))) (node (node (lf 2214830097) (lf 810727105817378832) (lf 2214830097) (lf 2214830097)) (node (lf 15503843527) (lf 119855089664044) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 882798991828877354) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 846777894948012052) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1044916484390387732) (lf 1335429)) (node (lf 1351717) (lf 85766202163224) (lf 1351717) (lf 1351717)) (node (lf 58829979607051) (lf 927840487338524724) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 1098983324385181746) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033385995) (lf 13087014936) (lf 891813892429758502) (lf 5033385995)) (node (lf 11745419407) (lf 85770228793372) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078755344) (lf 981897974907617358) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 10939727916) (lf 891816092660973628) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 112155286667304) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332555816989) (lf 122607492284428) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293453) (lf 8117369107938839773192) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 10939727958) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916332548252) (lf 918829986595848236) (lf 103916332548252) (lf 103916332548252)) (node (lf 1908965) (lf 882795693293994020) (lf 1908965) (lf 1908965)) (node (lf 3227973) (lf 127555697704972) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 765702101975515172) (lf 1409392645)) (node (lf 30239321546759) (lf 5771722776) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 102262634971194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 122610311954524) (lf 1990771) (lf 1990771))) (node (node (lf 81000833945388945089052676) (lf 89620667170844) (lf 990883183661285414) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 7527082315773431414812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482323) (lf 131949717749856) (lf 16443482323) (lf 16443482323)) (node (lf 1056887) (lf 1004423677276291154) (lf 1056887) (lf 1056887))) (node (node (lf 12147925125) (lf 107214463828020) (lf 111063023091786) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 918833285130780712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510666272924) (lf 115455096930316) (lf 121510666272924) (lf 121510666272924)) (node (lf 3522845) (lf 909801896888844296) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 918813493921251344) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 102258876825644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1004396186532397094) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 945866977925742604) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 107212047581200) (lf 1044936279626416164) (lf 4764803079)) (node (lf 57727112224777) (lf 131948912050200) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 1080977167783411776) (lf 14832738501) (lf 14832738501)) (node (lf 9224480056519836713138) (lf 1044957721713770556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 10939105320) (lf 1044936280029069354) (lf 13892706443)) (node (lf 64325524299827) (lf 927827290380304412) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003847) (lf 122604673400840) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023647) (lf 846751500762972168) (lf 2023647) (lf 2023647))) (node (node (lf 1261025489527685140) (lf 107214866743354) (lf 8117477222917199183932) (lf 1261025489527685140)) (node (lf 138001394393267) (lf 6442975272) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 860285395295158292) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 882795691481792524) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 1080943082922639376) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 981896874993221676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582820) (lf 1004418176765280294) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424599) (lf 828753600833699860) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271623) (lf 10939105304) (lf 909817290051633188) (lf 13745036271623)) (node (lf 33538124898341) (lf 119854821228568) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 927853679867445324) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 1044942878508122180) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 98966985670700) (lf 909828291744579634) (lf 1204243)) (node (lf 134702322573477) (lf 85768350122012) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357895706) (lf 1004423672310235144) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 738665111048454152) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 13087211584) (lf 9003002007648207601732) (lf 12550627475)) (node (lf 33539064504365) (lf 113258019799080) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 93463857414156) (lf 3522871) (lf 3522871))) (node (node (lf 4362346521) (lf 79173159223312) (lf 4362346521) (lf 4362346521)) (node (lf 15637995717) (lf 7527082325669036064814) (lf 15637995717) (lf 15637995717)) (node (lf 16175112397) (lf 122606955659306) (lf 16175112397) (lf 16175112397)) (node (lf 3490145) (lf 101165002522644) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 7305757411287486660628) (lf 90117)) (node (lf 10805813393) (lf 918813496874467344) (lf 10805813393) (lf 10805813393)) (node (lf 1908933) (lf 918833285130879028) (lf 1908933) (lf 1908933)) (node (lf 15705342156) (lf 122607895986226) (lf 15705342156) (lf 15705342156))) (node (node (lf 9740061023700435124228) (lf 102265520603160) (lf 8560280132286187012132) (lf 9740061023700435124228)) (node (lf 1351112876580225036) (lf 8322482200) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 62128917192783) (lf 112158508236876) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621122665) (lf 1099000917779185732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570224147) (lf 4295327779) (lf 8560136024794692288562) (lf 5570224147)) (node (lf 134702591025317) (lf 981870488995971100) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410684874907) (lf 105013292728332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 6272640657369000624136) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 112163273244748) (lf 1098989367538090058) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 119855089664040) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 860278799299035172) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 882803388063301644) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3309941) (lf 828753601907441700) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 85770228695064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 98964100350004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 107764958822468) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 8322048024) (lf 1098979475289178150) (lf 13624369291)) (node (lf 1966254) (lf 918820090991181852) (lf 1966254) (lf 1966254)) (node (lf 12470404365078690807826) (lf 119853210615894) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727732084829) (lf 1044957722653294666) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10182728842672787832836) (lf 95668450885678) (lf 1098981675520393276) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 131948911886376) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555702301) (lf 122608163454988) (lf 53332555702301) (lf 53332555702301)) (node (lf 3277077) (lf 101164197216264) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186389) (lf 119859854442586) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685050012) (lf 918833285130780716) (lf 12685050012) (lf 12685050012)) (node (lf 16443547813) (lf 90166329475108) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 103359462211596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7231925407792333471780) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8321859608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 102262903865402) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332403) (lf 882810542942093372) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 927848736091652124) (lf 828760199379959850) (lf 1171471)) (node (lf 133603213615283) (lf 810733702887145500) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810629) (lf 14966784063) (lf 1810629) (lf 1810629)) (node (lf 974959) (lf 1044956066809110620) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 107214464319540) (lf 127555697705040) (lf 5838675991)) (node (lf 12416630964) (lf 1080962874132037672) (lf 12416630964) (lf 12416630964)) (node (lf 778319) (lf 127556167467020) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 9003056017858387312648) (lf 3522847) (lf 3522847))) (node (node (lf 221199) (lf 702640711002193936) (lf 221199) (lf 221199)) (node (lf 614467) (lf 102262903357484) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 122607895887910) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 1044956066809085964) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 107212047908880) (lf 846766895268331556) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 112156629106712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523106831) (lf 8322203712) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528306044981) (lf 909834881834975295) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9346855575561) (lf 113260637044776) (lf 8117414162626811232298) (lf 9346855575561)) (node (lf 64325524299813) (lf 85770228989980) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248573974) (lf 1004400582565707784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067553) (lf 6051198663690790535176) (lf 8658067553) (lf 8658067553))) (node (node (lf 1946378251) (lf 113260637044800) (lf 8560280145480326545468) (lf 1946378251)) (node (lf 138001260109995) (lf 112155958018088) (lf 138001260109995) (lf 138001260109995)) (node (lf 843811) (lf 882810540257738772) (lf 843811) (lf 843811)) (node (lf 3457325) (lf 765703198936973324) (lf 3457325) (lf 3457325))) (node (node (lf 1564823) (lf 918813493921415184) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 981897974504865836) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575352874) (lf 1098983323579875366) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3391835) (lf 828755799856988180) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 8117414150532183326740) (lf 155655)) (node (lf 319523) (lf 79171280355344) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 7600977391653600460852) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211047) (lf 1004411580500721714) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731907717) (lf 113260637044760) (lf 6936741474914936373286) (lf 9731907717)) (node (lf 61026049810471) (lf 85766202261532) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 112158239883340) (lf 53331750395921) (lf 53331750395921)) (node (lf 1693423836756607080) (lf 990900776048754758) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10403094675) (lf 113260637044780) (lf 8117450195821876772914) (lf 10403094675)) (node (lf 134702859460757) (lf 1080949680798302236) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191345281055680184474) (lf 122606552645644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 747672310303211528) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 113260637388878) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311917) (lf 131949449314344) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1004400584444756004) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 103366441533452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7748380198661611896868) (lf 1597587)) (node (lf 125355399856260) (lf 112155286634520) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221707) (lf 100061330014262) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926084153425) (lf 122608835559494) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 24740957888523) (lf 107212853051420) (lf 8560136018197622521894) (lf 24740957888523)) (node (lf 32439284441139) (lf 85768349777948) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569875) (lf 131949717749846) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227619420) (lf 120952655151184) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182836931263069331460) (lf 95668451147822) (lf 945863686236028996) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 819750793317302312) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839366271999406604316) (lf 108858027065356) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3424537) (lf 7231970428395444469768) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730837) (lf 13087211616) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 98962489376812) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1004423674189283364) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 909834881834975244) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 846777896021753892) (lf 11074183301)) (node (lf 1035927981531652258) (lf 98964099989528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 112156629106752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 1004413780195098684) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 89620667432988) (lf 846777896424407082) (lf 5301723143)) (node (lf 8929061901273753084066) (lf 7527109337371195686940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1613973) (lf 122608834625599) (lf 1613973) (lf 1613973)) (node (lf 2105595) (lf 1099005860212703327) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 100066497888310) (lf 1099005864776204392) (lf 5838921751)) (node (lf 1515700) (lf 927843783054671912) (lf 1515700) (lf 1515700)) (node (lf 53332555735073) (lf 134148203995148) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260709) (lf 882786895388639244) (lf 3260709) (lf 3260709))) (node (node (lf 778255) (lf 79167790317584) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 119852807749676) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 882796792805621798) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162451) (lf 6567779561946705330196) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 89619862126608) (lf 9002857874867945439268) (lf 11208351879)) (node (lf 129205167055019) (lf 113256140750872) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197523471) (lf 8053850176) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662517) (lf 107758515519556) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361882121) (lf 10939531304) (lf 8560181056392919564330) (lf 44531361882121)) (node (lf 101716973740197) (lf 918820092333621276) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133398278171) (lf 882810539452432392) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658034753) (lf 8559955857719852957704) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 119857706909760) (lf 909834882237677636) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 112158239719464) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 909818389160312844) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627507527822) (lf 810727102059282448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027664488512300269574) (lf 6443155500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925291) (lf 860290894329774122) (lf 1925291) (lf 1925291)) (node (lf 3244381) (lf 828760197903564820) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 9002902902068126203924) (lf 1106053)) (node (lf 1368227) (lf 79173159485456) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 918833288083767348) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960495) (lf 1004423675128807474) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033271307) (lf 119857706909720) (lf 9002812839971183280166) (lf 5033271307)) (node (lf 11745452199) (lf 981870486713860124) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 981897974504931406) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8255266907) (lf 1099000917913403462) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013756563) (lf 119859854393388) (lf 1098976173398556722) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 100059182366760) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 93464864047116) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 6936741458422261956616) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 119859854393430) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 819750793317302316) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 860290893927120932) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 12348686348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 828755800930730020) (lf 1409359877)) (node (lf 30239724216359) (lf 4295327768) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 927843783054721082) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974511) (lf 12348809296) (lf 1974511) (lf 1974511))) (node (node (lf 42334217674757) (lf 878301993364799516) (lf 8117450189224807006246) (lf 42334217674757)) (node (lf 92484965266054652776169490) (lf 7527055294175667142684) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2007251) (lf 1080983765658763354) (lf 2007251) (lf 2007251)) (node (lf 14020088513050675216444) (lf 134148203995216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99516339626117) (lf 95668451377198) (lf 945864785747656774) (lf 99516339626117)) (node (lf 135801968418967) (lf 95663954444328) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 6375997452) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 9002857859474782650376) (lf 3326235) (lf 3326235))) (node (node (lf 990895282853224602) (lf 13087244408) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1441187619047702560) (lf 837769590141796396) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15638257831) (lf 1098968476817285156) (lf 15638257831) (lf 15638257831)) (node (lf 3260747) (lf 1098986069003108364) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006706695) (lf 112163272884259) (lf 101166076264484) (lf 1006706695)) (node (lf 22542605918217) (lf 113254932676632) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 113255469662272) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846315731) (lf 990895278490615868) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 85770228752412) (lf 101166478917674) (lf 11745239183)) (node (lf 1482805) (lf 837755300651417628) (lf 1482805) (lf 1482805)) (node (lf 16443482261) (lf 122610311200831) (lf 16443482261) (lf 16443482261)) (node (lf 2056415) (lf 747672307484426248) (lf 2056415) (lf 2056415))) (node (node (lf 13745439023113) (lf 102265520832570) (lf 8560172059089269456956) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 113254932676648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450596896) (lf 1004393986301149204) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3211559) (lf 747687700647411724) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 918813493921382416) (lf 1319055) (lf 1319055)) (node (lf 1459208065340948484) (lf 8322023468) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13282196226605860028456) (lf 105014501179430) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293523) (lf 738671708118220820) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 89620666875928) (lf 8117450188125295378468) (lf 13356032135)) (node (lf 1053937981793255562) (lf 6443155480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 8322482240) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 1004418178778546244) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956873) (lf 95668450738220) (lf 846777896961278002) (lf 9731956873)) (node (lf 103915996995733) (lf 927827290917290012) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626072694811) (lf 1004413776705437704) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105584) (lf 828752500516749320) (lf 2105584) (lf 2105584))) (node (node (lf 10537361547) (lf 131952334995520) (lf 1044942872669454404) (lf 10537361547)) (node (lf 35738222026797) (lf 113256140750888) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 101166478606348) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 918813493921579024) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 131948912312364) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155)) (node (lf 3408225) (lf 882806691967041556) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1098959680724140052) (lf 1597573)) (node (lf 29140078370853) (lf 918820090991050776) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918146) (lf 98962489655348) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 1099000916571226162) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 131954482479128) (lf 909828290939273254) (lf 5033517067)) (node (lf 16040452263) (lf 783712100156801052) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 981897976518230094) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 13087211564) (lf 909830491170488380) (lf 1220629)) (node (lf 1499191) (lf 113254932512808) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 12819300364) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326221) (lf 9002812823478508863496) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 13087211606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685099188) (lf 95663954444332) (lf 12685099188) (lf 12685099188)) (node (lf 15638241445) (lf 1004410480049553444) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 134152767569932) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 8117333094534983532580) (lf 2483134469)) (node (lf 30239724199943) (lf 119852807585816) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 102262903406650) (lf 1679437) (lf 1679437)) (node (lf 7852679251) (lf 127555697705023) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017446539126980612) (lf 107212853215260) (lf 1044926379995037734) (lf 81000834017446539126980612)) (node (lf 92487031319406406267060242) (lf 7600869292068403839004) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832787605) (lf 8322482272) (lf 14832787605) (lf 14832787605)) (node (lf 1056863) (lf 1044950569250971730) (lf 1056863) (lf 1056863))) (node (node (lf 810733704834072708) (lf 981891933230809140) (lf 945866984770912330) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 927840484519739432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 122609640030220) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 990866690986868744) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 79171279847440) (lf 270359) (lf 270359)) (node (lf 1441222253865320480) (lf 918836583665713196) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577781927) (lf 860285396503117862) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 990902974870536204) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617368583) (lf 734172510832263184) (lf 1098979475154960420) (lf 2617368583)) (node (lf 1400875) (lf 8322023448) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 113257751363648) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 1098983325056270396) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 4496654376) (lf 1098979475557613610) (lf 11745222791)) (node (lf 29140480991253) (lf 981870486714056732) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1004384089891045384) (lf 47834326425623) (lf 47834326425623)) (node (lf 1958111) (lf 882780298318807048) (lf 1958111) (lf 1958111))) (node (node (lf 1261021641035644936) (lf 1080966176089964602) (lf 8560199080687033729084) (lf 1261021641035644936)) (node (lf 103916399583387) (lf 131948912050216) (lf 103916399583387) (lf 103916399583387)) (node (lf 827459) (lf 1004400583371014164) (lf 827459) (lf 827459)) (node (lf 3195179) (lf 909817289648668684) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 79172890591248) (lf 1269903) (lf 1269903)) (node (lf 1679557) (lf 112156629106732) (lf 1679557) (lf 1679557)) (node (lf 1925227) (lf 990896932522786854) (lf 1925227) (lf 1925227)) (node (lf 3473751) (lf 6936723450620822208532) (lf 3473751) (lf 3473751)))) (node (node (node (lf 22541666164743) (lf 13086588952) (lf 990882084149657636) (lf 22541666164743)) (node (lf 24741897609229) (lf 119855089664024) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 8855365009061525962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 1044942872669577284) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 98960543219756) (lf 101167015788594) (lf 1543675923)) (node (lf 103916265447589) (lf 1080949679992782876) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 7748371176069194350600) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 10939760704) (lf 9003056050843736145988) (lf 14698111123)) (node (lf 68723570860085) (lf 6443155496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 1044957719029415956) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 990885382684229644) (lf 3359035) (lf 3359035))) (node (node (lf 6509830169) (lf 7600977371862391160848) (lf 6509830169) (lf 6509830169)) (node (lf 13356277897) (lf 95665833639982) (lf 13356277897) (lf 13356277897)) (node (lf 131957100675276) (lf 1004423674591936554) (lf 131957100675276) (lf 131957100675276)) (node (lf 3514795) (lf 990893083024130068) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 7453331363877431509012) (lf 155653)) (node (lf 10805805200) (lf 918813497142902800) (lf 10805805200) (lf 10805805200)) (node (lf 1613961) (lf 98962489475124) (lf 1613961) (lf 1613961)) (node (lf 16107995340) (lf 1004406082942500914) (lf 16107995340) (lf 16107995340))) (node (node (lf 9740061028098481635332) (lf 10939269144) (lf 9003001990056021557284) (lf 9740061028098481635332)) (node (lf 1351112876580175884) (lf 85764860084252) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 53331750412305) (lf 981896875395989580) (lf 53331750412305) (lf 53331750412305)) (node (lf 1693423836756623476) (lf 1004413780866187334) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570256915) (lf 10939269164) (lf 9002857882564526833714) (lf 5570256915)) (node (lf 134702591025301) (lf 1080949679992864796) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855771) (lf 122605478772748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 112163273277516) (lf 1044956066809086032) (lf 1286173)) (node (lf 35738221977629) (lf 131948912312360) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 1004393987374891044) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 990889780730806284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3252619) (lf 6936723459416915230756) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 2953117720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410416455883) (lf 98964368785460) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 107764488331332) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 13087244312) (lf 7231970444888118886438) (lf 13624500363)) (node (lf 16107552912) (lf 927827290380140572) (lf 16107552912) (lf 16107552912)) (node (lf 12470512451469747699730) (lf 131948912312406) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727732084797) (lf 1099000918181838922) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182836931263069331474) (lf 107214061174830) (lf 891820490707484740) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 8053424168) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 107764957872140) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293461) (lf 990893082218823688) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730843) (lf 119859854639194) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 927840484519739436) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 122606553006116) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 990895278289027084) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8117369123332002562084) (lf 10000343173)) (node (lf 100617059360903) (lf 918833285130780696) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 927853678659469376) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 882808887433527356) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 107212853395484) (lf 7231925411090868355114) (lf 3154255887)) (node (lf 102816619585683) (lf 810733703155580956) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007261) (lf 122608163479612) (lf 2007261) (lf 2007261)) (node (lf 974943) (lf 1044957723861254236) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 100066497396790) (lf 134152767570000) (lf 3691175955)) (node (lf 12416630964) (lf 98964368425000) (lf 12416630964) (lf 12416630964)) (node (lf 1827035) (lf 127550328922124) (lf 1827035) (lf 1827035)) (node (lf 3178789) (lf 738671705165299724) (lf 3178789) (lf 3178789))) (node (node (lf 516123) (lf 7526974222785304559632) (lf 516123) (lf 516123)) (node (lf 680003) (lf 112155286831148) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 860290894061338662) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260753) (lf 1098999263142838284) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10134560903) (lf 918823943845543952) (lf 7748479277853414228004) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1080976068271767576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 119853210615872) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 909834889686761540) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898509) (lf 10939449384) (lf 8560136020396645777450) (lf 44531361898509)) (node (lf 64325524299797) (lf 7600977378459460927516) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 105015709597704) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 828743704423596040) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 113262784528448) (lf 9003002003250161090620) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 981896874993221672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 3506477) (lf 101166210138124) (lf 3506477) (lf 3506477))) (node (node (lf 1826967) (lf 927820693310373904) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 113256140750892) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958123) (lf 1099000915765919782) (lf 1958123) (lf 1958123)) (node (lf 3440987) (lf 6936741465019331723284) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 8560136008302017871892) (lf 155659)) (node (lf 352291) (lf 981863890047156240) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 918833285802065972) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1004413779524010034) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174032212100) (lf 113262784528408) (lf 765703201487142950) (lf 79174032212100)) (node (lf 61026049777679) (lf 918820090991149084) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 112158508318796) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 10939449388) (lf 9002893911361545863218) (lf 12013707411)) (node (lf 134702322458773) (lf 85770229448732) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675162) (lf 105014500835340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8117315064743311228936) (lf 3227913) (lf 3227913))) (node (node (lf 51129237069837) (lf 113262784872526) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 131949717749800) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 101166076125220) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 107764488110092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 8117315080136474017828) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 113254932480024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314800843) (lf 100063880151094) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 111063493705802) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 9002857875967457067046) (lf 24740957921293)) (node (lf 30240126951443) (lf 1080949679992438812) (lf 30240126951443) (lf 30240126951443)) (node (lf 1089990970752647314) (lf 1080983764853325914) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025499227619388) (lf 122610311200848) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 99516339626131) (lf 107214061436974) (lf 990899682509815876) (lf 99516339626131)) (node (lf 135802102669463) (lf 837765192095219752) (lf 135802102669463) (lf 135802102669463)) (node (lf 12839492372788972978204) (lf 122608834625548) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3473689) (lf 7748479262460251439112) (lf 3473689) (lf 3473689))) (node (node (lf 846764701413228692) (lf 10939760736) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564859) (lf 1080962874132037676) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1044940127917113380) (lf 7047274567) (lf 7047274567)) (node (lf 3162443) (lf 107757508788236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 882806693040783396) (lf 13221798021)) (node (lf 1035923583015338118) (lf 98964368424984) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 1080976068271767616) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662515) (lf 103360469008444) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 107212853477404) (lf 882806693443436586) (lf 5301985295)) (node (lf 8929043885775664726162) (lf 7600896313666168111132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007189) (lf 122609103093823) (lf 2007189) (lf 2007189)) (node (lf 2105591) (lf 1099005867393450088) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 102265520652346) (lf 7453367414664683094076) (lf 12282159251)) (node (lf 1531963) (lf 102261024309288) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695248) (lf 134155384815628) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3309861) (lf 909808493555515404) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 810727101253877776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 6442975276) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 1004410480183771174) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195219) (lf 828752501322055700) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 107212048171024) (lf 7453367401470543560740) (lf 13355835527)) (node (lf 129205167022219) (lf 1080977167783411736) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644900102929465358) (lf 8322285632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615604) (lf 122608700489796) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10035172900632860393480) (lf 131952334995496) (lf 8560199070791429079082) (lf 10035172900632860393480)) (node (lf 101716973740181) (lf 8855355975473992138780) (lf 101716973740181) (lf 101716973740181)) (node (lf 67626206978123) (lf 882780300131205128) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657969249) (lf 9002677715489687502856) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 119859854393408) (lf 8117477227315245695044) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 112158508154920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1004413777510744084) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 91264834125836) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 7527082309176361648144) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8322203692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1004406082405629994) (lf 16040943819) (lf 16040943819)) (node (lf 3277149) (lf 8560090972305744085012) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 909808493958610964) (lf 1138821)) (node (lf 1400995) (lf 85764859985944) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 918833288352202804) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 1044932977064927282) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 119859854393368) (lf 846777896155971622) (lf 2885804043)) (node (lf 11745452175) (lf 85768349745180) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226540220432) (lf 113256140816462) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255135803) (lf 111057050402890) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 10939531308) (lf 9003056040948131495986) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 102258474057768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555817037) (lf 122606955347980) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195149) (lf 8560054936911655288840) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 10939531350) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 837765192095219756) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 1004406082002976804) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 115461069619212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 25841275035655) (lf 112155286667288) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634004080183119200394) (lf 102261024358458) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974505) (lf 14966784080) (lf 1974505) (lf 1974505))) (node (node (lf 42334217805837) (lf 837759151358033948) (lf 8560172046994641551398) (lf 42334217805837)) (node (lf 92487031319406406334308386) (lf 6862999529118679597084) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728661) (lf 119855089909850) (lf 1728661) (lf 1728661)) (node (lf 14020102025498824769596) (lf 134155384815696) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10537312389) (lf 107214061666350) (lf 1044943977549987910) (lf 10537312389)) (node (lf 135801968320663) (lf 819754091852234792) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733389981) (lf 14965932044) (lf 121510733389981) (lf 121510733389981)) (node (lf 3391773) (lf 8117450172732132589576) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 702640708586242064) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441222253865320508) (lf 918834384642424876) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16040911047) (lf 1099000915631702052) (lf 16040911047) (lf 16040911047)) (node (lf 3293515) (lf 1044943972181000204) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 13086933027) (lf 945857087824085028) (lf 1543577607)) (node (lf 57727112241189) (lf 5771886616) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 981897974504865856) (lf 13758980293) (lf 13758980293)) (node (lf 16846315699) (lf 1004423675799896124) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 89620667662364) (lf 945857088226738218) (lf 13892722831)) (node (lf 33538661834789) (lf 837755300919853084) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443285653) (lf 127558314950719) (lf 16443285653) (lf 16443285653)) (node (lf 2056383) (lf 765686706262343688) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 981886984287633466) (lf 9002893916859104002108) (lf 18143619751945)) (node (lf 103916399648939) (lf 5771886632) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 765693306889125908) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 101166075904012) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 927820693310341136) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 927853678659469356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145191) (lf 122606687223846) (lf 16175145191) (lf 16175145191)) (node (lf 3342675) (lf 8560027921910960783380) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 107212852920344) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 8322203672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 927853679196356684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 95662008287276) (lf 882806693980307506) (lf 10805715081)) (node (lf 134702859460787) (lf 8043708243428550230044) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825608357357961290) (lf 74773166686216) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 6936714436824497684488) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 131954482479168) (lf 8117513256112264724548) (lf 12550643867)) (node (lf 35738222026781) (lf 1080977167783411752) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 846770192460890124) (lf 3424567) (lf 3424567))) (node (node (lf 6509830173) (lf 927820693310537744) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8053850156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 1004411579963850794) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 891813891221798932) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 9003056024455457079316) (lf 1138823)) (node (lf 55528357437477) (lf 981870486713761816) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 981883681256456244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 103366441558076) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 13087211544) (lf 101166210482214) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 810733698323677212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 113257751511118) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250171) (lf 990902975072010314) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004465171) (lf 10939760684) (lf 103366441697340) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 5771722792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398229021) (lf 14966784012) (lf 51133398229021) (lf 51133398229021)) (node (lf 3457297) (lf 846777894142705672) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 10939760726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332548252) (lf 819754091852234796) (lf 103916332548252) (lf 103916332548252)) (node (lf 2007269) (lf 1004411579561197604) (lf 2007269) (lf 2007269)) (node (lf 3293509) (lf 882808885621522444) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 56628540203047) (lf 6442811416) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 918836586887086138) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679219) (lf 127556168122472) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098442) (lf 918820090991108124) (lf 8560235097389424853030) (lf 81000834017453136398098442)) (node (lf 102816619602099) (lf 810733700605444124) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400389) (lf 122605479125012) (lf 16443400389) (lf 16443400389)) (node (lf 1007735) (lf 1044957723190165586) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 107214464090164) (lf 1044946176573243466) (lf 1237015)) (node (lf 9076653869361651826838) (lf 98961818288168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 120959097602060) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 1044909887320621064) (lf 3408159) (lf 3408159))) (node (node (lf 270351) (lf 79173158895632) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 927843783054671916) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1004400584578973734) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 1044946171204288524) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764852231) (lf 89619861667856) (lf 7231970443788607258660) (lf 4764852231)) (node (lf 32438747504683) (lf 927853678659469336) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 113258019799104) (lf 1695823) (lf 1695823)) (node (lf 68727597867123) (lf 1099000917242314812) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 95668450738216) (lf 7231970447087142141994) (lf 13892706439)) (node (lf 64324987412517) (lf 85768349941788) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 1004392885984198664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445859000902036996286) (lf 74772159496200) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1261025489527685128) (lf 102265521143866) (lf 990895278289190972) (lf 1261025489527685128)) (node (lf 138001394393259) (lf 8053588008) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 101165002383380) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 90165322481676) (lf 3309867) (lf 3309867))) (node (node (lf 1564827) (lf 79173159026704) (lf 1564827) (lf 1564827)) (node (lf 1876165) (lf 1080976068271767596) (lf 1876165) (lf 1876165)) (node (lf 7449960523) (lf 1004423674323501094) (lf 7449960523) (lf 7449960523)) (node (lf 3490135) (lf 747678907372978196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541666164741) (lf 95668450738200) (lf 1044925280483409956) (lf 22541666164741)) (node (lf 33538124898317) (lf 131948912312344) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 927853681478058060) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 1044957722250641476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 107214463729708) (lf 1044936280565940274) (lf 1812111379)) (node (lf 103916265447573) (lf 981870487116922908) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003542139083) (lf 1044957718224109576) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 8117306057544056471560) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 13087244352) (lf 990900775847329862) (lf 12550627467)) (node (lf 33539064438813) (lf 8322203688) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 1098983322371915796) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 1044928579017981964) (lf 3391803) (lf 3391803))) (node (node (lf 4362346513) (lf 918813494592765968) (lf 4362346513) (lf 4362346513)) (node (lf 1908935) (lf 95665833902126) (lf 1908935) (lf 1908935)) (node (lf 16108044516) (lf 1044928579018416170) (lf 16108044516) (lf 16108044516)) (node (lf 3539297) (lf 1044936278552674324) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 846758099175309332) (lf 286725)) (node (lf 1335331) (lf 8043708236831480463376) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 98964100087860) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 882810542271004722) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098951421956) (lf 112161125400600) (lf 9003056033251550101540) (lf 9740061028098951421956)) (node (lf 1433647) (lf 810733698323644444) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 981896877006602316) (lf 62127843434513) (lf 62127843434513)) (node (lf 1693419988264583272) (lf 122608834707526) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5570453523) (lf 4496818220) (lf 7453367409167124955186) (lf 5570453523)) (node (lf 103915996881045) (lf 85769960816668) (lf 103915996881045) (lf 103915996881045)) (node (lf 138003407790235) (lf 105014366601228) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 6936723444023752441864) (lf 3482023) (lf 3482023))) (node (node (lf 15944730714125) (lf 113260637110350) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311925) (lf 8053850152) (lf 68723839311925) (lf 68723839311925)) (node (lf 1597603) (lf 765702102982148132) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 1044932977064558604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7231871364596804927524) (lf 1335435)) (node (lf 98967120789636) (lf 98959536488472) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206509478091) (lf 1080962874669400116) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 122608701341764) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 89620666974236) (lf 846767994779959334) (lf 909820593553129611)) (node (lf 1966224) (lf 85767678689308) (lf 1966224) (lf 1966224)) (node (lf 12470512453668770955282) (lf 8053850198) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926889558109) (lf 115455096930384) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10182836929063844724740) (lf 95668451065902) (lf 909834889216999492) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 8321859624) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 107758515421196) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326229) (lf 1044936277747367944) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638229) (lf 119859854671962) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 98961818288172) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 945846088077295652) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1044938474622779404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 8560090981101837107236) (lf 11074084997)) (node (lf 127005875364007) (lf 981883680853491736) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 112155958018112) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 1004410481660166204) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 8117369126630537445418) (lf 5301739535)) (node (lf 133603213631667) (lf 6863008536317934354460) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810581) (lf 105015977697340) (lf 1810581) (lf 1810581)) (node (lf 909407) (lf 1098999263142862940) (lf 909407) (lf 909407))) (node (node (lf 5838659603) (lf 918841538581725238) (lf 1044950574619754578) (lf 5838659603)) (node (lf 12416630964) (lf 102258876825640) (lf 12416630964) (lf 12416630964)) (node (lf 1827023) (lf 127558314950668) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 101165002031116) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 7600761199080276983824) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 113254932676652) (lf 1614019) (lf 1614019)) (node (lf 66527500738601) (lf 1004406082137194534) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293521) (lf 1099005860212703244) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208302727) (lf 927820693310300176) (lf 8117414159328276348964) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 112158239719448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43435743043599) (lf 119855089664064) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 909834883244310596) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361898505) (lf 5771911208) (lf 8560172049193664806954) (lf 44531361898505)) (node (lf 64324987297813) (lf 918820091662532636) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 122607895642120) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 6936642379230459625480) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 10939449408) (lf 9003056046445689634876) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 112156629106728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876579) (lf 1004410478975811604) (lf 876579) (lf 876579)) (node (lf 3359023) (lf 846767993437601804) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 79171280011280) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 1080977167783411756) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 105015709876266) (lf 2056427) (lf 2056427)) (node (lf 3490139) (lf 7231889370199221420052) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 9002857866071852417044) (lf 286739)) (node (lf 417827) (lf 981863891926204432) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 8043699249423435006004) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 122607492530226) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 10939449368) (lf 8560054953404329705510) (lf 1138699)) (node (lf 11142328850567594852366) (lf 927827290380107804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 1080976068808933452) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615707) (lf 1044957722384859206) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 13086933036) (lf 9002902918560800620594) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 95660598984744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029609626) (lf 122606686879756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 9002758780282980319240) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521685) (lf 113262784905294) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 8322482216) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047258181) (lf 105015709827108) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 108863999754252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3539321) (lf 8560036937906308562980) (lf 1089541)) (node (lf 1026919682161262724) (lf 6442778648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 100063880413238) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723024) (lf 122609103994954) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 42333143965709) (lf 878297595318222876) (lf 7453367402570055188518) (lf 42333143965709)) (node (lf 32439284424723) (lf 85769960390684) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810643) (lf 119854821277786) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 127550328922192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 95668451344430) (lf 1044942878038360132) (lf 10537312403)) (node (lf 100617327796375) (lf 95661806960680) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441746460) (lf 111057050353676) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3490073) (lf 8117414143935113560072) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489084564) (lf 13087244384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564855) (lf 98964099989548) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1044925280483532836) (lf 7047274535) (lf 7047274535)) (node (lf 3195211) (lf 990899676335603724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882795696851320965) (lf 107212852977692) (lf 891813892295540772) (lf 882795696851320965)) (node (lf 1035927981061849222) (lf 927843783054671896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 112158239719488) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 122608163618876) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 891813892698193962) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 837755299040804892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482309) (lf 14965932095) (lf 16443482309) (lf 16443482309)) (node (lf 2056439) (lf 666607512983797768) (lf 2056439) (lf 2056439))) (node (node (lf 12282159239) (lf 107214866481210) (lf 882808886426894396) (lf 12282159239)) (node (lf 33539064487979) (lf 102262903357480) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1004392886789505044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326245) (lf 1044916484389896204) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 837748699420753936) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 131948912050220) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1004411579695415334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227987) (lf 6936714443421567451156) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 107212048367632) (lf 882795692287361060) (lf 11208417415)) (node (lf 837765199679471754) (lf 113258019799064) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644899552838074382) (lf 131949449314368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 945863686705791044) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 13087211560) (lf 1044928579018293290) (lf 10035389081661512728588)) (node (lf 134702591025331) (lf 918820093944234012) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398212635) (lf 1004410478170505224) (lf 51133398212635) (lf 51133398212635)) (node (lf 8657969217) (lf 6272631650169745866760) (lf 8657969217) (lf 8657969217))) (node (node (lf 85232590957988797898440714) (lf 10939531328) (lf 8560199085085080240196) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 113255469662248) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 81370236452884) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 990883183660941324) (lf 3309875) (lf 3309875))) (node (node (lf 2214830105) (lf 810727104206766096) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 119853210615852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 9002920916466635718676) (lf 1204357)) (node (lf 1466531) (lf 810733698323546136) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 927840485727911988) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 1044957721042681906) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 10939531288) (lf 882806693175001126) (lf 5033287691)) (node (lf 16040452267) (lf 85769960357916) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 113257751429198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315739) (lf 122609103142986) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 131952334995500) (lf 882808893406216252) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 4295327784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057755) (lf 105015306240012) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244301) (lf 6936777487219280986120) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 13087014998) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399665309) (lf 95661806960684) (lf 103916399665309) (lf 103916399665309)) (node (lf 6778560549) (lf 882810541331480612) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 120958627840012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 7231889378995314442276) (lf 4630585349)) (node (lf 56628003282983) (lf 113254932512792) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058123378647646346) (lf 1080966172667019322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105585) (lf 122609640865874) (lf 2105585) (lf 2105585))) (node (node (lf 80999653353768227677749252) (lf 878304192388087836) (lf 909818389563260966) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 810733699129049116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787653) (lf 131949449314400) (lf 14832787653) (lf 14832787653)) (node (lf 1056891) (lf 990907373118521426) (lf 1056891) (lf 1056891))) (node (node (lf 12147990677) (lf 837768497676632116) (lf 1098987173078532166) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 98960341893160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 115461539381260) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8560172030501967134728) (lf 3490077) (lf 3490077))) (node (node (lf 990895282853224596) (lf 79169132363792) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11806492703664705601568) (lf 927841584031383596) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 860280998456541222) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 111056043720716) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 119859854393379) (lf 990893084097871908) (lf 2617319431)) (node (lf 57727112241161) (lf 6442975256) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738507) (lf 113256140750912) (lf 14832738507) (lf 14832738507)) (node (lf 16309182643) (lf 1044938474623066172) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 107212853706780) (lf 990893084500525098) (lf 11745222795)) (node (lf 33538661834773) (lf 918820090991345692) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269451923604) (lf 134155384815679) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023663) (lf 101164196659208) (lf 2023663) (lf 2023663))) (node (node (lf 10330320810210796666888) (lf 102265520914490) (lf 8560181066288524214332) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 119852807749672) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 1004396185324437524) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 846766893925957644) (lf 3326247) (lf 3326247))) (node (node (lf 1826977) (lf 79171279978512) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 112155958018092) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 945860936248999974) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 9002749779680795328532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 10939072536) (lf 9002893903664964468772) (lf 1122313)) (node (lf 8633913991695749628042) (lf 119853210615832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 8043708269816829296716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170760) (lf 98959536521251) (lf 891813893235064882) (lf 87970662170760)) (node (lf 99517816152213) (lf 927827293467426844) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357961242) (lf 1004418174752014344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 10939727936) (lf 8560280149878373056580) (lf 14698127515)) (node (lf 68723839311931) (lf 113257751363624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 882798990016725004) (lf 3506487) (lf 3506487))) (node (node (lf 2214797329) (lf 79171280175120) (lf 2214797329) (lf 2214797329)) (node (lf 1630405) (lf 8322285612) (lf 1630405) (lf 1630405)) (node (lf 16175161549) (lf 1004413778987139114) (lf 16175161549) (lf 16175161549)) (node (lf 3473761) (lf 909828289731313684) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 6272640672762163413028) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 85768349646872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 981883682867068980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 105015978426428) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 8321785880) (lf 990893084232089638) (lf 13624270987)) (node (lf 16174669969) (lf 837755296490553372) (lf 16174669969) (lf 16174669969)) (node (lf 50033618214931) (lf 113258019946574) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846119099) (lf 1004423676739420234) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 13087244332) (lf 990895284463304764) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 119852807585832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605853) (lf 103358321360908) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 882806691161735176) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663780156267462668) (lf 13087244374) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685099164) (lf 837768490630152236) (lf 12685099164) (lf 12685099164)) (node (lf 1876165) (lf 909817291058266148) (lf 1876165) (lf 1876165)) (node (lf 3342661) (lf 891816085010481164) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 828760198977306660) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 131948911886360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 927843784262795322) (lf 51132727140427) (lf 51132727140427)) (node (lf 7986896979) (lf 127558315606120) (lf 7986896979) (lf 7986896979))) (node (node (lf 81000834017453136196747268) (lf 918820090991370268) (lf 8560280133385698639910) (lf 81000834017453136196747268)) (node (lf 100617462112403) (lf 8043591149838238384156) (lf 100617462112403) (lf 100617462112403)) (node (lf 14161584277) (lf 122606552866852) (lf 14161584277) (lf 14161584277)) (node (lf 1007727) (lf 1098993765584724050) (lf 1007727) (lf 1007727))) (node (node (lf 1677910035) (lf 98966986227764) (lf 115461069619280) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 981883680853491752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 120952655151116) (lf 778331) (lf 778331)) (node (lf 3440927) (lf 8560235080896750436360) (lf 3440927) (lf 3440927))) (node (node (lf 778273) (lf 702640709391581200) (lf 778273) (lf 778273)) (node (lf 565315) (lf 1080966172666970156) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 101166210342950) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 120952453726220) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 837759150552727568) (lf 7305757420083579682852) (lf 4764917767)) (node (lf 58827026571307) (lf 112155958018072) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535523139655) (lf 6443155520) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 891820484734795844) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 102265520603176) (lf 7453331375972059414570) (lf 13892968591)) (node (lf 64324987412501) (lf 1080949679992602652) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617996332616565440534) (lf 1004393985495842824) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658067577) (lf 990866690986311688) (lf 8658067577) (lf 8658067577))) (node (node (lf 1261025489527668744) (lf 107214866972730) (lf 1044938474622943292) (lf 1261025489527668744)) (node (lf 138001394393243) (lf 8322023464) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 122607895740436) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 990882084149297164) (lf 3391789) (lf 3391789))) (node (node (lf 1826971) (lf 810727101253910544) (lf 1826971) (lf 1826971)) (node (lf 1613957) (lf 112158239719468) (lf 1613957) (lf 1613957)) (node (lf 8255266891) (lf 1044940128051331110) (lf 8255266891) (lf 8255266891)) (node (lf 3539287) (lf 8560036929110215540756) (lf 3539287) (lf 3539287)))) (node (node (node (lf 22541666230281) (lf 107214061027352) (lf 1098968476817162276) (lf 22541666230281)) (node (lf 33538124849165) (lf 8053850136) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434573) (lf 112156629188684) (lf 62127843434573) (lf 62127843434573)) (node (lf 135805928259766) (lf 1098986074036666436) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3422724115) (lf 100060054863916) (lf 1098979476094484530) (lf 3422724115)) (node (lf 134702859493557) (lf 8855419025868775440412) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003542139035) (lf 1098953083654496264) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 112163272966220) (lf 990902974870585418) (lf 14698111115)) (node (lf 68723570860077) (lf 119853210615848) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1098959680724262932) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 101167015542796) (lf 3473723) (lf 3473723))) (node (node (lf 6509830161) (lf 8043699229632225706000) (lf 6509830161) (lf 6509830161)) (node (lf 1630345) (lf 837768491032854580) (lf 1630345) (lf 1630345)) (node (lf 131957100675276) (lf 1044957720505810986) (lf 131957100675276) (lf 131957100675276)) (node (lf 3162467) (lf 1098979474081218580) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p30304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210436445e3901e178a2b4c8010ad11d0e3ff85688e8320142b4473f900615a20e6c74103991cee3a181cc8e671cfc0e647038e7607320b7c73302dd004638180108dff1bfc00846fb8df6004237ac6f500210d461d3835086a70e9c1a944f78a7e13da26ec54109b913862a084e089bf150426f44e38a82138a237c54308dd10761e1841c88430f0c210441b8786106a253c3c5094d153e29e854e8a9b14f42a64295842a0a52921c201248548ce1099232a3cf1bc48f3521d8bc248728ffc65723fd47261df91c8a36708448d951df8782477a8f7c54523dd46961d691a4844f012c113429d87620a72114c211045111ee2a3847a84df08541374273842a09ca138c21504e114262a2850888730f2c21c4433879610ca23ac54708e911ce2a3847288f3151c23c4339875e0ce219ec3af06790cfe1d7833e86db0eb41b64367875a0d9a1b2c3ad06c9093e109824e8497084c12542518426094213ac21504e90b2610b82c8859b085c16644ad879a12b2124c21304910cde1d7833686770ebc19d42d1842e0b42165c21705950b3e10b82ce84ef085413b43f587920fd221ac3cb086910de1e58436a493186c8ca45118a8a1442286c5450a19142e2a2850a8a1f1514287518d8796463291dc3c92491489e10a92268b0f161c91d430d8b460c32116c211045906de10b81b6a41703fc15b920b025149760ac925b8fea1cae415872a849b16f4126473d8e7a073292cc04107ad495e90a83d6a4ab04045e052538aee19b2928c7770fbb1fec3ee477590561dd2927c66707ae208e3ce8822a49b03fc5e04295852a0274139524b8e4a208a924c0730b7a0fd2923c0db01ae00b21ebc3bf07ad490e29e86f10a9d47e624491f8a45f05fc06781ea8e731e4c39c4619840248ba2a9c53d0aa5185e30c86170b113bae3fa8829905620a2774cf311dc2064c7754ecfa4863ba40cb81991d9d3ba677481931dbd49162d985d8a4873b9c76c81951e5d49060338045011948fe1498270a4271694909523d8eda1e525e0c3bf0082049c90a83d695c32f04477cae115a60dcc557486f91de227403f886ea45f14f4378854f23d246425e0d22f17a20dd45e0523b8af2008c1274369875a0da291cc04700ce023291bd231246548d600f808ca467019c12752318b7616dc36e42b7841e0ada917c37d071230e2916c5a1045548ae405870f8fde1c3a914c0c505210dae1d6836aa44f17d40528274a4431b7c33086ae84cb488413252258b1e173a132c20d01220992911c58f07ad45b6226844b088245b2910d1a30e25487e025813a8ebb0f0c2f0875d243b083404d82648f3b1fbc3ce422d8b4a0134116521b8b4619b2392c7ef0e4948662ce866ca42f0efc22781952392478c90ac79f0e4f1e143935213809a08aa908c5750aee1a82901c56d0ade1a828cbc5bd232d1b5636a86d10d9e091c19f81e105390ee637183a504020e2c1dc43b78dca0eda186c211061a480a907c44b01d62802906d1a30e89482e3b68720a4130f242a383f4a40f026c131476d90621db2902c2110602480e025822ca403035407b51ff822e12b218fc3a9063d1c2e3858796a3cf0e948f343d5806e0f528fec3c900da037c1fa424d842601cc14d824ca3e30f242a391f11ba947ee0fa820115b147e6247848313f51d9e4218766a3ef07540f380f68e6b20e439a51f5842609328cbc213232d47ce0b384f88c63183c31844778a8e037c23b51f180e60fd28f7c697095214328f6c5e90bfd47ae29e820123ce15448f4c78f0ff31fec3fc51e784020eea34ec3ad0d3a185c36e51e58a8a0eb434f86dc836f195c08b82cc836b06d40e781b6a3c70b7c07f8128a3c3164411151df8b6201841f751dd84a6476e8c491d98106475e3a3870b90661c2a8eac79507ad474e3eb88430e51474612c9188a39f1bdc3ca43d1877e0f428e6c20905c609e411243d9877e0f623acd1cd0eb11eb63d691cd90621e528e5c7ad10621d12110c03d041a09ec2cb8220a393164c02083d8a38f040409451c58b2a0b9c11251c383ea07342a7873b10861fc28e0c3c50c76040425351bf825246f63a5872390221c8a8ddc1430cea057434491b98e5e1fec41651b78752050433b83210d1246d63b98843104d46ce2cd8228a3630f2c2fa80a5086946be8d7900f06063fc28d7c30905f63ffa8d6c30905e23fba8d2c69d06cd042e085810903d51d468d2875088ef189423b51ab80e200b23abc54708ed1c1638287568f531fbc3d451a990621eb23d0c5a3045d1bde37b87a08003001c00085af047d469e3d091a59062201a8d1c8310eb11f463d187ae8dfb1bf43e848098b5a0fb237cc6f910111e8e37c87a2844f08441808226a3431ec441287ce8f6b166c115475d883e1c043ae475b8422089a380c7010f691d4e3a988330eb5467e7e8904d05fa4172115c211045546764188750845f0844117519b8fee1c7640b871c8c0b080c0d746018c0a15b43005199829e053401644538162114a8cbc073049d46562a2842508ed464e3bd8843106946461d283b88e0f1fdc38388150c5d463e05680eca31b05cc0bb8436a317074c0ed81b2a31308241105187a30e462416c82e3207d462682d82d521fd461e82590f305ba448a1e9c3bf07a53d168c39189006200d47a25189a30e3b8c01d8ecea30f00cc01c803f1da1) (ReplayFast.packedGroup 6 0x481e3719206a3170f341e5850a9853193490c4c2782ea06c2611c679063d307e0bd81ea9833143c609c1db0ead1ce639c819c975f1cac3994ac383b6143a525c0bb13e31c6c3cf49418df21e5a49fcc29175e27c4561820325e6292c4a0893f180f06d48c581b325ee03da4f8cc2913e230640e98c13180d306691789f098274b5c6138c2303fe4a243c787f9090a30642458c132492307c976c517248548be61392d715864bcc61184851832186c5258941127e06d48c581b3245e3e9423c817102e603ac1f9802d008a3cba613cc2725da27c497a8c191586080c9798a4b128224fc90081b503664bde022808925c94bd696b848318454bce9798baf18514bce6148c071586144c3728c2304024b143478533183d4ac695883ba975f301c1c58baea5bb0eb496e4ac39586308a978c0cd04b64b6a561cac318514bbe395878b07754bb696b848f18452b0e5618c0725d707cc968878f0ff2149492152d79852308c6038baf04024b5a79ec5a304513c2e3ec87f49df33cf477c82551e151f8e3f187f281df031c07752e9a56a0f5a973c7d70fe2154a965c16525954b960b8817300594b2e1c092caa5c707ac197829ca5c3154c92d815ea5871b941c592c2a5af1bc496b52df881e185423652dd8d320da4328c6510db94b6e30a828ea5b3012c11752d7a5220ee296ac6f90e8d48be52585130a2e48bc0d952d38dea1d1411252d1871a0eda967c6d7053920ce29286e30aa118c63fb88150e3a1fc43b380c50c1e18c4419825701e14b360b292cb8d220d4a964c5eb04e14b1e37292c5a3221ac44108788a58707f405892aaa58309741a952bfa492109406e80d90a1612ac01652bd90021f64271528584024a1295dc55324b6057295cc135035d4ade11192b58e9e1e7a959d191256349dc0ae52afa3320cf2956c69f0a214aae8c8928d01dd1ce639c883ea4eb05b434a83529497308c1b78c290dc6301c10092931852308c52592ab18264ab44f88485183249d428b8c1f2492037c15052ada556304c1d18c291846250449f820324ea144c28b91eb183d49d61b79274a557301c6148c2306de148430c52a980ce47d2953c6e30a42481a952c14302b94a8e306846ca543076c07b529582ce147c940c68f09f1292e94a8c2706de30a437083a31846301c10091910f1a205452592850a26145c60f817718521b841cd869f0c5e143c306928094970dbc6038c2718521b8410091910f161cac247848313e23064101854701aa480403b8a4b07360eb40ba81eb027a057294fc429014d4a762128476a4df49bc317529b884a4a660c0869f0a1d4a5e41e87f90a9d4a566098c2706de308c3768489180e0804949d28925231e3c3fc8552a51f1bbc8c8528d8e3e1e3a945c2010de246443c4875f05010a168c882850ec61e32944c6f123214a1e023822ea50b1bc48c891e90aa14a0e06a9248a503109460c527f8f22206a93ec6f50f2949ee38e87f70aa549e608d81aea4df49bc2a952778e5e1e3a903d2070aa149d66118619180d49ce34886b0a4e31544937c7f910310a4630a8290a4db1c9c3a0526b8dfa1e6a934c68f09ed499e222906ea4cb189c153526390421fca8cdd19b01e149863c787f92485497e34786b0a47f1e7439f52378b4208a2917c177183d48a638187f0a4470274052875680c7018c03281eaa3d705dc8f580f7035e033c0688135025e00b290bc6e30a9e481e3f988210d6147ce37f873ea3d705dc1ed8089011606bc22d812f085600b28f1c5990bb147860e68802a3bb186c23c51d5803a02328e6c593249d471606380f0a387011c3ad51ad8dc6463e292854e909b164c8ea484b8a7a470a424c213246d211e01a91dc908b0e948f5484383e2463a420c545245d20e601b92228ebb026c3ae4837842648fa419c3ab24510ede1d283b687ab0efc1ea48318082485a415c5e1240d209629f91f290130f044044817807e47123fdc59523991fbe10491e08fcf01048f14793860e46b2159c20f0565087e104821e87770e941dd428f87560a3a133c20d04cd098e106826288470f0c21145518a7a15421f4c3c107d10fbe1e083ee86430ea419042418416090211fc20b047d090e105824285230eac148441f8786107a18ec3a90639088e1048222844b082411242bb841e0aea15cc20f05710ad610782b4876b0e941da43b3874a0eca252c3c509490fae1e083ea87db0f041f644a1878a1282251c3c5094513e629f84f888db150c23644f58a7e13d239dc7930e751e463c987908f071e4c3c147798f261de2398c7930e6107363fd81cc8e6f1fec39b47bd8ff61ef23c2c7fb0fcd1c7e3fd871e8e5f1fec397416f8f0a05ba008c78500211d3e3c2874e8e371e1438d47118f0a1c423b8c7850ee11bfe3f786fe8f8f1fbc3e347198fde1c623e9c7ef0fa5205640b88148f77205c3dd476b902e1daa3b1c8170ec51f6641587d88bc720e42f14821907220da3f1c8390fc51ede41c87b68efb20e43be475f90721d7a3ffc8430ffd1c0e42187028fc3210c3f047d790861f5a3dcc8430f711dee421877a8ee7210c3b94811902220823f6c8110fd91fae41287ea8f8720943e147b1904a1ec238bc8250e2d1f0641987c08e8720c43a146f590621bd23e5c8310f951b2642486c8901f21343644805908a1b22401c84b0d91200642386c88fff)) (q (ReplayFast.packedGroup 6 0x344668d8d071cb6345c6818d1127663522688c2db01fe133c1d88d1104aa4d546a14d59a7521a123a0c7411ab20b9c70c53b3875a0bfc1cd53b18b2a18f411182b70eda1d12688c03f0b2a34441114d7d8e061e1a688c3ad0e9a1c949c281288e830b7416d8d7c8563041c32284a684ef360c401423d869e344407f83bf075e0ec41c08375185a2fec15884cf04160eb41d8823d04761d0437a85db011e09da9d7c27926da34429d6c5e90c054eae1bb8ba0a7531e44417477185721dc43a053a78dd61a14417879107754e961c68bc280b7082c04a805b00214e8e3b682b6a7431c143cf4e5b9cb6341c68d935b85d64d6a9bdd19d047d396e72d85971a49396e72d937b1a854e7e2b7939d8afa180a72dc4cf075a0ebc12a8d250086396c93182d32739396e6818d251cb6010c2678255273b4ba43f74e5b875a0ebc16982e705c20b2c326839b1cb54e6e2738420a71316b402c85cd0106121c1f644cf899e4d348fb9388a733020c91585cca72f1bdc1f653959a4a09ec6f74e658b5a17323e8c7d1083d36ee6dd82229bbf02440498def1bbe39929c9c03707ae1c2c0415391895e143a9c7c7a90e7d4e362ba86029b5b36b42c8858f1b2d36b673c85971b594e2e3ba8732a7130ec4150538783560e7a3edc19702511eee3dd87daa6ff0434168537d82864c448dc8158a6e7016404253718afa19b26f1c0431bc50d0e1d78342a6df010c9b5d2e904454d461d683af1cfe4dac70351d7812202ea6f1d2e92311377e1d683b10bea029413b4ddb8fba200a6ebd2d50b99374e2f0841e9b931bf43d34dc5a3ae46226c1c543019a07326a8c7d30e99343637f874c84a316f40398250899f133c6a88d0d09963722686cd0d1bb637142248dd29a1b4dcc6c1935105a64dfc6eb8dc90b2e010c112874d0f3a0f646eb8dc91ba6112c6864dd7899e13446a84dc5a6fe4dcc6c1935105a637062cb8043044a36ee3a6879d07b136de2d683e88c73026c2f08420899f375c6ef87450eda1d2c408935105a64dcc6c1803f0e9a1c940948127099e18e46db8de28c734dc40f9935105a618e43348667071a1b946e291911b821e2c17487751b764c6c15b4db79b6e13146ed44cfa6e6360c6db8ddb0b2e16546e484cf1bc5377e9bf93731b0600fc104935105a6089440b85971bc6377c6e44db7a6e6360c10493871bc64dbc6db8816a6df4dcc6c18dd7007e4d44169937d0e99377e9b98d83007e4dbc2c884031bbd4dbe9b98d8326a20b4c112936f1b8a0bfc6e05387a6e6360c01f935105a613246e48597270e1d346db8224a70f4dcc6c18dd7007e4d44169937d8e4a4df29b8d3871bb64dcc6c1937b1bbe16449a882d326fe4dc401f82250e9a1c946eb937da6fa04a29c3d3731b064dec6ef859126a20b4c9bf9371007e08943a6879d09860f5c6e45385830a0e7a9c1c19302514e061c08bb8a6e335449a88dc105da36ec17e93711b894dfe9b98d831b6f4db46db827b1a194df60c283ad032e0e7c6e246398c7a18e46dd4dd7820203fc6eb937d1b7546de36f91b6a6fb0eb41d78117822e195c1684639875a0ebc31c863b05a2045c6eb537b87624d529bcc21f26ef1d2405d5371a6de0eb49b88bb8a6df4dcc6c1827926dd4dce9b98dc0a6eb00541155373a6a20bec18182eb060237146f18dbb1aa234349b992131b914dce0c9863d01fe4d4416987e70e421db415c9371869e4dbe6db936d875a0ec4964536b8c9a0b2a9b4c091017d1d2638b8748a4a349449935367875a0e6a9b2c5ad26c701641f75361807e46f609391bd0445292632281070949291e5248a470a2e29329afc2250cce4d76408874aa6b70eb41d782cb059215bc9acc017045d4d5e31e8666a6ab18d41515353a4a2138a9a8c3af068637029a7c0470f414d361d783b12697019c1245349874e1a443ff47738ee61e1a955c1fd25554d1e3c8880ea68b010c1e892b52311194632a8650980b300c4f5848b18094d0e7fc914505ce414a9a0c0af03e2067299fc6fd0ad14cf633a814309c54bce0ff80c725e6154a99dc20303654ce602b8037010a1c2c1e951ab83d604548d553378cea050c37481fb02b21ca439787d7105a138c34483e3266b1704205533383021a7c286522f8dc648ba998c0cf01a200b2946d28d07750d460b2869106a14cbe33e833ea65b1b8c28b8550a6571454207847d22fd03be0ff848501dd4ca61ed84d6a64f19e40a58320a64b0e5412e92cca647050c33a84e0a643196c18b4a37890628da98fc517190d4c760fa8525240d4c6e0a0867706414c6698b8bf10a322ac298bc5170a4a2aa298ac51714454c4e0fd815ca62319d43424115822a04440f54b038a42148c28a8b02a61f4c3c290852514354c3e534852314454c3637492bb83f64aea985c175072e06b264ec1f914230e1c1db4a09993a284423e8a08993b122c2408c9ca6131b94347851b25894c1e1d6817503d54c160ba836aa5af14dc95c92d700594c0e31280df08f14a7e06c929e9847052c611527586e6097493a530185ee4b6297fc1a702154a261a992ff23211a56100825d06e61a540b6928906a64bfe3be8788a5fb17ac13952fb84024a2297cc14b0cf207343bb831ea4f707fc93d80f0a5ef015c12052f58be609d2979c46d0f761fda96bc171025e06ba931c10d059148be2a792630d5d) (ReplayFast.packedGroup 6 0x48ec6f0828904851f966bd8ecd09ee18ec072859307b21e6c408879f0e36199464d87838a8a151c273851f1d4638fc2f484391bfe351c0478a6f017d13de0728ecd0b260f643cd88110f2a1db43cf889f19aa14ec2a28ebd079a47fc70b925700b718f43938593077e0b7c3f380ff0cd2199c0f781670c860ae415b851f09ee0e040a087e50fd21dd43c1873b2636016c96640e59d9a164c1ec879b10221e7c39387950eda0efc44f8cd50a8a039475e83cd23fe385c107863d095e3b1425a8d7b05be1f9c07f866703de062c15b93e90a4a19a29f4c53b0a8a151c6518c9902964c8c06593e78fb21cca072cecd0b260f643ca87cb0c76129c0808d7b01ca4f962638ec499373b142638d7a8a5b050c0fd86e324ba153a072c89f1d9a164c1ec879b102218ec3ca87cb0942129c0808d7b020a03e400681430562385c3f6879f0e36335429d8c9b00ee01149f282d30276056c0c287290a5a14ac35381fb25761c0c6a380e501714f9644f85450cd2199c35386a91cb20bcc60e81fb2375326e2c983d90f2a1f2c31d84a7020235ec1588e1709421e6c40883cf113e151464d86690cce1aa472c82f3266e307264dc59307b21e543e5863b094e0404082800d113e12840a1879b0f3e1c6c66a853b0a8a151c9f28661195e326c0fd852502b21ca43818d47018e02e29f2c7ed1022164c1e78529266e19929f1c077266d4f860349208a7bf015c37a53d590521cca9c6c56b2719281e075845f140d4f4e22283d8a4f30b4c17392371b61495e25a8d7a9a0f341c3cf4e3f8a8a151c538c0a50bea10e2537c27d04f639649e88db094db1c8c532c79b07a526f626d84d908ce11948f0489f913e131c6bd84c51d9a12bc75e8101098639f40208a65087647243cf8727024e0b9c6d88e3f137a29b41c993db1cb129b626384c3095e13146bd8e7d1d7a3b3402091c9020229c2532c545113e14e40c284c7098612bc2628d7b1cfa3af476680410b26040492b812294ab11f42418a64948f29742448a6c8197032406586f4937b15142a389bd279e3a8c53d8a6f081e29a24dec89f08ae3a8c75881e903ae151c5378a8108be121474789bd07fe03da44fcec50a8a28740eb81df035e133444f4a3b8c9a19b251cc1d703be4b640d7489f9d8a3b3493c8d7b27a6291c9ea8d4725b236c416e8e17113e09ec6ff88a386aa0e6a44fcec5113e228c28b8a3c9147151451d489fa4f235ec7628545143a351c9e98a471d9a061451c854714f6227c4518a6f1502145409793df1b620b7401d8e1726d63af424f84e71d464f8416785770afa10e4047801d014a48246ff8e8f04f64da41f38a54a7c33b149e98a471d9a4f7c6d882dd1c2e4f546a38355148609ec6ff53dfa4f235ec1138e3ea7ab3b149e98a4724f235ec7668e3f1cb20b8c1138db0a7a749e46bd8ec50a8a04dc50e527983ae3b142a28a1d03be49e2523c545148d4dae2a293dca5b7113c1ec524ba49619a26a6c1d703be29de09b81ae943b28746a68a770a4a29ea6a6c5190a3e2a026a1ca3b0a2e290a68cc4cd1af534569e78ea294eb033496d4a73a7ba135a538d21502451c3638b870c94ab1c5c37d4a39947229cc2a28a7114ea145c52a820107164b123fdc32306810b666a3858f27a6348c3fd8d1505b2341402083d70f3e1c9c3a78d191a8635342628d41032e04a417093de9a87348c172822327bd34662a280f9020203fc69d8d190cae12b216ccd151a8e4f4c691858f03ae077c26384cd096a35040d98d4d1a761aa431d8d4307ae1e6c408866905c60b646858d19021a487a6a1cd1500864b646854d159a8e4f4c691858f1a2a010c6858d431a3934566a38d1d05a61fec9e98d230b1e350c9b58d0a8ff74f4c691858f1a3a4f541698d431a16010c12a82591a1e336403387fb1a0a0c141768d4d1a3218f41eb879b102219a426386a91a811fee6918d431a16010c9f082ef06463534124829307ae34543cf874f0ff54f8608d8d231a86342c02182d3062e346407f84c507ae35043cf81970e4e04a26a1c2d306020c0c1758d051a9a3464020863d01fe0f5c3ca879f0f361db43938d42a7bf48dc68553dd879a47fa9e9c58f27a634741a582d305fa0bfc1748d051a9a346407f863d07ae1e543b6834906360ada9edc5a105f608a29ecc04724594f5e1738222a7ab0d2c68e4d2d9a5a48ec68752d98b424b629e9c0430082342c68293d18b420c1c96c53cf8a8a151c9e6c5e908654f2e37186b4a7931a7c0c0836aa58b1b9434792c48c87190c34882b8a62b14843428eeb0a9d287650e9315143d4a864a085cc839f073c95053c780c208fa9e2c29323e94e6e049844727354f0e2b284a6a75f09fc9d753c185be0ae29dfd33308711f4e3e9876ea77b129400583eea7770b8c13f8224a7730b940c991c6a76f17ac30153b58bd617fa9d9c29325f94ebe1708193237e089276dc5e9086938662fa84369b934b548c44d498b5a01641f64d3d894e37244044d378646093a68bc5af25ed34462d685ce9a0f1c9c0934d03808608923a0c03b006a3b6a11ecd071cb6349402185971a221d0468b8d031a424ebc16d80ff044a1d143a6874f0eda1c940948197047a34f415c84b90c8a34da3a0c7410b2e010c68b8d031a424ebc6a480ff044a18f43a2874d0e961db43928d4390220ae43f383810cd1))) (q (q (ReplayFast.packedGroup 6 0x1e7c38d85db0aba0bdc39f881f0cca1aa453c8ce319d233843538355002a09d253cc58f04b2173a40fc45b0a8a321499b8a608e7f024c2a28077008a1a9c340845b190a2984986815b08be1ca43eb84e28d4f199433386a705a604ec0c280b90a561c0624280c724f50bde2b2830b09e21b24227803d00f2163c1ec87950f96139c25380f92352024c20e83a10e020bdc1ff8d9d08be3692380c30b09e21b242b2844f007a01e42c783d90f2a1f2c27384a1094e051c8d48093083a1e5c37c879b10221e7c38d855d0e0219942e585cf0d4e15146578a790a4a120c95d807f01711c0603c86830d02159427384a701f20e8417b8cbf19f90bde0eb81df05ee487c9e881b285ef0bdc1808e028d9312d403c8e691d0639cc223858d0c76139c40f8e271a2a351c38086c9044e366a380c4e707864e6c3d987010dfa1cfc00784a69a8f151c2d785ad1a33373491d8e609a2b39a42a2854707fe398422d8e6d08be31da364c53b1992177403c86810d06177c36488150aba00ec273863b0b1a111c0498cef04b233f43ea87cd0f9e1d3c37c87b10fd61fbc2e6841d0cc214a4241862e99fb177429d85df10061f7427384a1094e051c2718cd587c6102a386c19101d21c3405c481f9d0612d4739863b00f21634664853b19aa382467e8d9b041234542ae85e11be6346440f86f90b9e095412c8dcd19de389c03383230526092268cc6650cce1aa416988a31c8d3456273863b0b1a0f0c9cd87b30e02204437e873f0cca128425385a90b5616b435186a7028e4af267ec58d19aa29bc7044cd58c760e843e5881d0cca199c35482dd1c8e4f446cd4c9b84f637ca5f8c4ef09da478257ac5471bca48ec749410d821a0b3a278c4f1096a3ae2278c30b1d3e01e47648af5099639dc222858d07b21e5437b8a6519a614ec2a2854717e20ffc22d8ead1d1a117c52e8c7518ee31e41f6814303f60564278805d175d2fc61858e9f00f23b2457a84cb1cee11142c683d90f2e1be471c8a6503d2075c2a38cf917e2173422d8ead01ee47e49074bf184b2089c6d54af799f20fec7464af5807a132c73b4a6f8b424c02532c5470b5e16b4469cddd24763a32412c5eb0bf91566376926e861701e40eb81df099a35dc6b681af088e024c2ac882511a612f46b3858f007a4b6c3ca879f0e3602fc0cc830b1ac1234e6bb81d703be06bc6ba84e70a8a2fbc98b8bf0904b024c22382d3104a1f2c4698d4f0b2200ec325874d0e321e7405f83d90332359c6b084bd05ea35d41d08d5a91a720943e582f91ab60e842598d74904b0b4c04984470e261d143258d4f061235840cc80bf007a13246b3464b8b2200ec1124559899a156432582ff1abd192e0eb81df035e0e8c2acc59d1ac209f413f8d571a9e08a42f5859d0da6077c17c836926ea09d21d0c4e705610c2e3e591a9074212cc6ba84e727360ac42f08d5b06aa355a072c5a3061208ba03cc0e511a6351c32580791af6134c1868db104f637fc71f859d08b64eda03cc30b11a639f46a3803d01ca29bc7628af509663af4080855907b21e543cf91a90f961c9c38d84a700f215946ff939b10491566072830b14de12cc75e81011d8a2bd44698e7d1a8e00f42ac8a65094d29be26280e48c970394262864b14de0c2c0eb81df0a8a06bc5544a6f899a0392325c0e51a32351c07281950c951e862cb8d0286170394185864b898a3b12260c01724690c2e4698e7d1a8e00f4185844507a61e7c39380e50a8a139c75e83cd23fe13043258e171af612b407f8195002e04a416987a0861703942a285471d460c2c75e864b095a009444fc5e908710c2e751830b08d23b12185cd471c7e37fc4698e7d007a2bd41e987950f3e1c9c38d80791af62bd46a38e3f1bfe02444698e7d007a03942a285470bd229bc21c80bf002a00940c2819902760c2c72c407995ea351c048820d11a639f401e83bf01ca227c0ca810102524da405c86f505a609ec03c8db1269e33f2532c6fd14c91e8616d87a11b612bd64698e7d0876110c68a48d389920392386c70d0105209671f8ea28e5f01842d883ec851318ec92591c681cb3ac4072843b1a8e110468a40e581ca39f4202828889ef15142a3845f09ce2bd2144c0e51cfa33f42618ec51a8e07a40eb81df099635ec0d781951d6203dc07583db1389040e1ed89fa81cb039401e8d4681cb3b342c983d90f36204427b863b0206039493c866681cb227c76684f70c76164c1ec87950f96040c08084a50286046c24d80e5079e0efc66a867509ae144c1448661023e11a475184f10e5e32343f4c1fb0fcb1ba42a787839dd61a22397c5130a76151c29b8b0915ee234c0fd86e90a9e032c914446988ae4f3a144c513113e18ec2c983d90f2a1f2c08084a50cea050c3cd88110f3e1c9c8d48cd50a76471c33481ef0d1e1b7c3448167105a209c3c281cd0ffe209404b84690bba107a081cecd09ee18ec072859307b21e6c408879f0e3635ec08186690f064f92081c7e51af63b3427b863b01ca164c1ec879b0fda1e543e5919d0dee0f3c1df889f19aa14ec33084c71d8a139c2758ea31c7e37fc081852f03de32a410681430cea127c0ac87290fae1c0c271809500ba1bd2081c89f03f61ba408193e32375040e44f86e903f6335429d8547094a002c08181590e521cbc381882d0d1219cc33b83ef1d1e) (ReplayFast.packedGroup 6 0x23c9e7843b08d232cc0758da51d5a4f447278cbd84fa066405f4cb3a79e15142a385e90872023c21d91d7017209f40c28cb3103f365440f8d9099674f4496c83011c4131e69168d4e97e337d491d8db895e725041ec4a79804a04ea423c057108d29be65985191971281e2a2851f262e2fba402c03b00f216440718e3f0a8a151c9e785e90876115421c8015011e0074402827b04fe355c6f98df907b21e7c38d8a07030a02e407080eb011a3382503ce3f1bda37a440fc5450a8e17a421c8025002a0bf409d480581c64f3c21d803b00f2164440f879f07b2201240fc54501c6151c2f48439004a023c00a93cf087611a401d80790e361d3c05f864b030a0b4c1d18185027635dc0cc8d60900b151407185470bd210e404793cf08aa11a403c8d671cee201438c874d0c960b4c407c34b1c4d201621d803b017e06140cc8e4709e2389a39fc27f05c6192a398c10705711c3622f872e8d930f644f880be8d4f16bc02b8257047d19962c891d08bc716448c445df8b1e0f622eec03b01d113c617e83a2861b16442c7858d1b360c3474140e9805e00f49168d9a81c7038c26380e889df17ac13a44ed87b2366c185c04b24590bde2d785ad028f361491d8d9c828b08043789261077503a607180791ada119404980e90986359c2c7803d088a0f643ca86f70eda46a46b8845f07da1cbc20f800b00a2354c2b285db0bc2355c149883704920d3418d82bb1ab60c8c6af40e99ad203a41fb8d6681d301e46b4858f0a8e48ec6a980e907fe336c02b939301d635c2074c25504ae353c9ec8cda81c701e40eb81df0a76151c18580e31aee35b465e81af1b020f0c04984470b1a051c6b3803d25b61e543cf8797233a46a4388871b0df2119417b84210ace17742ef84ed1ad248ec1ff8d5319b6015c07482570dea48940428241028a1a04341873102b113b66c08d771ace163401e92db0f2a46a4223809303ae077c0d782f7083a117c6b842f788ca163401e92db0f3620443ca86f7078632f429d854509ce13b46ba83cd23fe356c107863d05ee1a0434187430bba105440187dd09de1374270805f07d913be2a38c950a322bca232c5470b5e16b46a9923b1ad10bde31e86650cce1aa416e8d611abe4f6c6a74147896235d42738d7103d2075c2a2854707ee10146b48cdb01ee281a071c4cb09e20c2c03c84b50d920efc2c7803d089e051c0718e9b1d4a18ec1ec879502ae1d0c104820f1b4229bc70641578a8e16bc2d68dd124763a12071c44f007a01e42c783bf096a14ec2a3809309de334476081571072038c3ca879f0f2e1bdc8ce91a90e221c6c37c8421083e03a427682f708ca3a2491d8dd90b5e015c68b823f2672173c2e686770c1e05043418bf088cb16b402c84650bc60fba277c44f007a4e6c26cc7ad07b1055e03c858f096a33dc1ff83d91d121e548d4841f08be3aa20a3c4f106161b24227803d00f2163c1df84b50a7615142a3855d02ae334474d8ec1012617742ef83d90f2a1e7c3cd871b10221fb426c8cf707fe3a240a3805d00be116c754845f18ee31e452e84ef0a961c0c349c72902b9051e25a83ff1d121bdc74d80931d82159c2b2855d0dea0fbc40480f9028e105439f44d9896a13640758ea88bc7173c04286810d06376c99144d9889e038c01e858f07b21e7c38d80e90f2e1be4668853b017206640c68e5127a236a412c8a7927261a04341805523c1038e2c7805301c64e4c17bc2591b52089c71b41578aca1574278830b0d92113c01e80790b1e14ec2a383d90f2a1f2c17b8ccd1d4a055c67984d905621284253800d001604142f186931ba2064691d840a81d3113c01e819101d202e2349c795233a113c01e82571a2e08fc38680cd25f1178e2a2854719c51366666844f007a163c1ec87970df21e548ce86f70aba14ec2a3869309d613646a48e852476374402b82571a2e08fc99c85cf2726173433b860f02821a0c07180e923c113663498ccd089e00f42c783d90f2a1e7c2b383bf0a76136440286a70122178a402c45b18fd1a9e2a3849f19fa00447428057247637422f1c611199a14ec22d8c8b0d021a0c2f1880489b318442758693089e00f42c783d90f3620443cf871b0f2a1f2c37b85650a2e199434086830ffe200c3f887bd0d4e11bc26c84db1a291a9e0de80c90d4e154a26cc7bd039a152c236415786160bdc7528ccd09e21b24227803d00f2163c1ec879b10221e543e586f70ace15942ae83bf0a7601dc40f869309d60ffc74281570c22345424f84d909b6032c22d880f0a2e19943418803039a152c74b480f8a76298c645868302b61cc6398880e9a2b15942ae93bc99fb127c1f386f48d4f113c01e85190d4d055e1ff8e8500ee333429d854707d20fb426d805d08b63a5c63c8a5d0a962ebc0ab481f889e00f42c783d90f3e1c6c3ca87cb0a8a151c15884a71c1a003407c881f19c7116c63b481f808a151471782ed08b63a5c09d8c85030a1a9e24280b885ef13c418586c9089e00f403c858f07b21e543e591a90aca157404984e70742107425084a700160bdc70d8a6f1b6a1a9c68083ff1d26117c75a46a78f2e1be43cf8711089e00f42c7825914f2173438680850dce4df217bc565061613c4364844f007a01e42c783d90f2a1f2c27384a70942051c07c91a9012610741d085e10f2e1be43cd87ed1022)) (q (ReplayFast.packedGroup 6 0x2bd4393876d0eb60efc2d5811b199614ec2a2851309ae0f3424d91ff08ca055c10782df00b71f9c9278bc10cd20adc0c5818f00b614949f443479b9e1d6c1df80c919be20e43ca8321028e02542d184b31a5a13147468d15060608bc00a8587068e0c8c0ab45878f9615142a3820f0c8a0e843a18e850bb610e2091c5ab0246065467e41478a8e051a190c5c10b0e0c823adc5471a31161e2d580c919be00d412c85910a8e1d6c11187450e9a1d2c3b687cb0e4a1e7440891bd0252299468a81532476161c0ab86791a5a239c59f93b109662bd2473c8e7107212c47304b3fa4a2137a33cc645056e1294993867926a5161e2a3923b0192337c9b583231a5a161c1e288391cc2132457a84650cd2129c28f84c31d1916ae08080ff0b5634b432b815694cb373c0648cdf04b200d42c882230e9a1e741eb83f71b991d6e16982e705b62bd4614815685ef151c6d840c999fa03242e080e302360ffc3ad8e4905ee15d42b581d703be180c1d18537035d03261ff80c90eb6392417f8d14900b375c111480186124d3a3adc3ff05ee15ac67e875b045636723adc2f70aee17042c888050b56199e01f93ae8b57151407c8101095a34b22b0c11b1965032617b857915ea11941ff80c888cb151431d863d1a5a47fc0ab40c98b820c8468a8dcf00ce2bd42b08d9d01921db417388010492163417b8575012a0a4c6fa8465080a3982232c03f041215142a383bf0e861784742843319fa10ec13d83d9256a205a064c58d0f2a032401f840508c9158617b856b0457011c11542f785ee15840ab446587ae398217bd3e11b9e019c0f286d905520bdc19d824e85ef4f846e792332552032417b8d9d0ac62bd416f856315ea1634232456386064d3a232cdcf0c7a20043b7879d080a496473042f7819200fc16d8591050e373c67e82931bea09ec04882250e8a468c3b682630aca2002064c5c1064102562e085a70b5e16b4064809519be4f84232881f18f20bdc2d5815705ba158a2d5c5a70b5e16b404a8cdf0ac3158468a4563899a2bd22b0d3e11bd911962d785ad012a337c06482d30b4e373c2b082f7250e4d3c2b78af505be345423281568ac30b6c0ab8ddb1a2911966e78323059a007c69b40958b5a16bc2e080950643038c67e40958b5a16bc04a8af51ada032416985a705ce0b7c17b81570642004c3ad4321a41234dc6e741578a8e35ea04ac5ad0b5e0c846a38037199616ac2aa855f0ac2158c29d8547099a119426284b307ae2994696879502021f2c25284a709ce13ac0ab8e3f0cce05540a984e30fbe1cec02986f5012a2fc2333c5af0b5a12cc69684c514ca157c266846502020c846a380370aaa0f5c3ca87cb094e13ac252879f0e221c9c66585ab0a76048c28c86670b8629fa333c087010a07c402a805327ce138a190c5ad0b5e34542e0866707ee16b42d7832109922bd2190c0c90b5a0b941738b3505ed03262d685af0b8203246a3840519be0c84333c4cb18f10c862d685af06422bd40648d47199616ac2d485550abe14ec0198b3f05ee0c743a2874d0e961f2c3928811024e12c469641278202129409384a70cce19a40a186830d1e4af259fc5ad0b5e03246a384b11a5a16bc2d68d6d0192351c1fb8b3506422bd42aa82890986299259ace4905f608b2144c1970d520a22190c0c90992351a18ec2590445032670b80410b5a16bc6b68ccb0b5615542af85610ac6169c29d8547063a2bd41eb87950f3e1f2c3938b35247648241ff805119be0c846de936b05de34b408084a7094a2f0409486f502ce050c2718155182e03249f34b359c2e01042aa8d6d0b5a16bc18e8af507ae1e543b685ab0abe169c6e788012466337c1908e0b0c9a0bbc166801f049d0c8602083d70f2a1f2c3b680ff17820adc0a983210eee12cc3ee8d2d09c61292400c31b0646382c07f82b6863b385c0208dff05ee16b42d78d6d0b5616a42aa855f0b4e493c34185c3063a373c90483ff23e2014466f939301d633f218ec04107ae1e6c4088669249e332c29d854724762cfc40087751cb2382c18e82eb06462cd272cc04107ae1e543b680ff056e4c6c5e04b3f8a8e48ec2a2868f0d4a2cfc17d8e489997151c665923b198137fe2aa855f1bfd385e2d685af0aaa157c2e0881f18f20bdc266804315ea37fe92783d70b864ada6fcd35d044537b66e78ddb80ce34da6d8ce492476371a6bdce0b247636f26b6c5af0b5a3452696c5471bb248ec7444cf18b8232ca60bc547182e131428c8a6499bf151c678923b19bd34562a38e2b2476370a67ec5471a59338e8ce870899a3095412c8cde85ef151c17b4b0b98f2038c5858d40999b1c443d542d985b234a2659c4cd18f3038c6824b0b85b213446944a6f82b249dc8c84a0794de2c2a40fc0e306163412186c1070c8a1dc2074c04b0455038e2a2854701c638fc40293cf0bd2115421c801518f203a4186922d1b110c3665985450a8e17a421c801d011e00549e78455087611a403c830d0bbe1e7c38d8a0723ae02e413e8185245a207a503c0e1245a023466e44ed8876151c05f8185140e2fdc2428be8861b10ec6cd8e7727a2391c13e819926d21c6c3cf843b00f20c342764cb3a79e115421d846900f207a40eb81df00ee03dc659871b0f3e177c6cd8e771cda4f440758e47036609f40cc89c0996715142a385e90872) (ReplayFast.packedGroup 6 0x3548ee4db980b637826d8c04307b136566ca8db112ba0dd446a4db186ee0e3445a4d95929a25ec1c088b89af70e6c1d18d6d82ea0db26a3c0190036185a69dc58f07a934de5b0848516cd34b627d8436980f080c6034d238852036423a4d198b664f1218fc677063d343e0bb850c8cb31b5c36886590c2d340e0ec81d1035d01b603681ea88df033430a846e81a3080c06881ea99fb16bc11f4cf1899e095471e4cdf83f20562448c5190a9d223e44788910b11332e0f981fd03f226d2660c53d0a82329a659c61f0b1121163788844983f151460f4c878406480260bc1f503352fc60ff848526592cfe374931088230f0437b87430822352259ac63d056d2bd637481fb25ce4c8a532c2e705be362a415c51714d1200608080ff1c2116ae07f82db1781161e01f91bf0445088611085ab0b4613242c38e268b57088467885ab099208ac71345ab844216ac2c8803f096613247398e471a5204049d745ab8992366a144d21502510886110822b0b8208842668c790082163c1eb879f0e4e16ac08083cf00b60a244008219013204a4262882b1a46065472a482ba75e0b62400c101008216946858d9501324e0a110c5ab0b1e170468e80e3007204041eb879f0e4e08846c885a309da38840c9812905a608a2276c5a3061208a2110c5c11a3a038c01c858f07ae1e7c38d8795234616ac080822100b609649d78ce71c42019c276456385260d54954857504e113b62e080e30072079436c859d0ac6180c71a84ed1bd20a4c41b824906aa0cea276c43b04f602448eb84ed098a38e22b1c2090aea17a42f591f51c5e37a4143827b105508862c780950ac6010c4008d1d07ae1e7c3cb874f0df208842e68de90c4e239e2ce88249003158c021858f07ae1e7c3a782230ff70b4c1a545638192163c2e088011a16347440f85630606010466c83d70f2a1e7c3cb86f70e221be43fd48018b5603242c785c101c600e408083d70f3e1c9c4738d9114ca339c9a7880105a64e0c7104a65812a163c2e080e300720f5c3cb86f90b9e1734373879f0e221e543e591a90dee040432d80591a924e241f793930c1a4c4406384c5105a38e43de832108d9239e04a858f0b82038c01c83d70f2e1be42e685a50236075c0ef8547098a36946d581af032a2a3c2418a948ff702542e785cd0dce046c32d81d703be01649b9938907de0554988882d098a1fe40d78553152a047c5a045ab8b1e12cc2e08d3b01c600e41eb879f0e9e16ac71b4679a622176e3eb88268b571704071858f096616946d4822b1ca20b8413f8d028b4b168c2c3c303045111962ce9219084315f42fe428985de1fea115c2ff0695063e6d581971b29026604c8d8b05c2381204cc2db05ae365202dc5c100b6038c687405b851237342e0818f0b1e0f5c3cf872700b6376404c8ddd098a3794115842105ce0b946c28dc327b6371a210c545238e0d1e0c28538845703241448dcd0b82063c2c783d70f2a02646ee805b1bb213146f2863b08d237443cf872723521db421d85371a1e37549dc809308be371c20f85e11b720e7c115834d06aa4f046de409981920a246e685c1031e163c1eb87950f9646a402d8dd90456046c660851309ae0d1c04c93cf1ba1026629d85450a8e139c22184a3190a129c63b85650c8210845308c87013207ec37489bc868f016c6ec82890b8237340c7858f07ae1e548d487cb0f3e1c9c38d843b045615142a38d0f032a04a4169859d0642374471f85e91b7210e49b4801504f608bc6c2432189ce4f0c9cd428980b6376426484c31bba046c0648dd50512374417bc455279d0a262a2854708be139c21f932918ed016e02d84b11b99016e06483c10b82163c0c783d70f3620443cf87270f2a1db42a283cd23fe36f4107849b0456330429d84af096637746f282df0c7a016a115c545020203fc6ec93dd1b79063e0208043103e36120abc209102e4834415412788fe2dca091c5a304550326064858d15ea163c264875a8193032466f85c10642051c40f80330a8e048c2d2804d024e2bd426184b11a5a34540c7923b1bba055c17b82fb045d063e7468b3502af0b9414441278992048e0918d2d0966048c6968547068e48ec3ad83bf0192337c41c879b10221e7c3ca85c10642051c40f8033031e12bc6ee41238eb6032466f85c10642051c40f85ab024e055c091858715e9048e2628321028e1d6c1df80c919be20e43ca8095024e055c10786450e86176c2a3834724761e7c38d87270f961db42e0881f0b5600cc2a28ddd02460e840a98dd10cf210e4219811f011e33f421d8dd501d602e2093c321028e049c17c8464859f38fc36981df0a8a151c1b585e9059e009421c446586423cf40a341278936151c1a3923b07921d6c1df80c919be20e43cb87c10f3620443cf87270f2a1f2c2e08321028e207c2d580330236332c29d854515ea063c26b8465094a129c473815502a6299492791c70d061a040c28167024e138c29c87df0fae10ec6ea873b0fe218a4073854f0931299619081470b82299440f48e78eb617041908147103e16ac59f43478eb60efc0648cdf10721e6c408879f0f2a17041908147103e16ac019834715ea063c74684af1a5a161c4738156967f2f04532c2e51a2a4f6c17b48e79b9e0c840a38d1505d61fea2c3c3bf10721e543e5876d05be2f040a98678831f)))) (q (q (q (ReplayFast.packedGroup 6 0x1e842cb804325d150c612283489e4f3c9c1a4542f8b26421aa16c3191e4f0c8c18b4f05a85a3bcc7828f26a85b50b4811825720b150b612c8253214116de2db91f4a85716dc14d91f4a8531bdc3864f0584aa3c12744c2571d11507e129941ea84f18f43344f15a0ea409c12b8ef69e073c5412a8f02a84b18ec3345423a8463cc477a82551e0d508ea11906904ae4092a11c25304b242aa3d6c7ad083d50865908619162d42ee5c2861916b540a68a1909d04ae3c8a77cd0291df1423e847825704b2407a847d03d04a6423a814d0bb04ae096481450bba0fa094c85d541f80ae4762a0ec59123b300d48ec8222810f0f5401b8086a83701048e65379812209ec9bc53e98b2e06ea50fca1f27da4fa2a0cc37507122eea5dfc37d18612b465df8aad06e62b42a0bc5910375505637783baa68b165c9a254138dde18ba948d29123cd204e409862ca8231bbc316540f884a11d2a06c6ef0c5a49fc9474bbf87120dd45df41bb84f606ea8acc1d103c203da621c67509b931066208449087e4532620d159087a454250fd3ed03f207cc50f4acf98820ddc1c68ace988331041ba8b0895a7310c1bb838d15a5310e58683751885502e22291389d371ba474d8b3ea8134ea48ff424180c209028dcc14323724c42a03c13703694da609b9368a31f1b7c8c751e18a8219d48f053bda77a4b2a9fdc6eb27f5501633086df03fa28449d49310a8070b8480d540183f207bc4e14adb8a2e2b6a6e2c8210d551e0e37486750f0502166e28084a7ff0fcc03a47318c7a1cc29fec1b3098e06b29fdc6df18d94a5e2929296a7f307ec94953f78dd6464261acadd186a0e0463653f5a7ea2bc41bb8acaa7eb4bac1ba8c3ca7e716d41fa5391a72214429f8c0d508e94fbe37486eb18d1483e375920ea3b700d48ed521f8dd6487a9f6c20103ea07ec50c4c3798e22b7c1c08c36a7d72b8c28c8c66a7d3295c0f78adc989b31349f48c5708fe312a9f4c483091231129f3c5270a3e32125dcc3871771486e326921a9a6f34dc4ea847d13a517be2f78272a7cb02840f553e385e20db29f0c14b27614f4e24d9332a7a325c44b0847d12c94f2e0ed836ca78f085410b896b245625329e2c6df0a42153a9e1c5230c314f0699293bda32649ca9dcc5210a2e303a953c47d254d488633086e924414ec628c816710954ebe1e69333134d4e6e3ee878e923314cc48c4a9f8a26135a0cdc1ff090a154a08fc11f070a07bc8c8878b0f1e1cac39b819a86e30dc454e8375173d0dc61c28371153d4e2619d8339029e47d292cd2590e654e0e64e86611ab10c36107830ca6f7496c2a744a98952109428453758bca17f29b4c53703694d76109821706714d4e0f7854f0fea1fcc39587350337066c0ac5221a442153a9a7c5e50bfd32ce3118cb285870b0c1b4491b87262a8248cc4a91a1d195e10b83cd0cae162243cc87910f6162235cc91912361622345c2c106751a1e34586b90d0d48863fa87f31052208434286bd24414d1e04e8272a673474c98953278286492a98bc77d0e794c361c583b699ab01dc66a5297a52e49ca980c8291042198496d52f9871a2aaa979c6e90aa534de2458d36a5cf07bc36f8525252e4f2a970c1fb03ee275a96fc6e91715333602c9365199a020a96dc6ad0d7a1a12966d1d302b94af61c68618996f076419f4ca182820c7a647cca1196e11f464752bb8dda154a95cc6ed0a993b1602c8ec51cc94ade0858150975f2ebc0ac52b58dca492a8dcd1b902b94ace08084a4a5271ba4943c15d23721a1293dc043044549e69bd8744a4df16c49e3526189062c820ddc03b0376475a39cc03b017a06ee3a491888343059c39c925e833f0d5418a415f833e06e40d0415b82be06ec0ad419b8382066a92cc775063d25064a083d0a4af0d541cf52518dd6492a927cb5309062d62925c1f9256548d617d91c298b31a3c9a34c4d989a31a423e8c58a45706041b6470b80e647d2043c70b010d48a602b8ea28ea316bc35387510b991dce37581f90ee5487e0fc920fa32248369d48688a4131c2404151ff8dbe1984342406580ce019419f51f98dd207ec2a951bd88fa46f28f8c68f0ffd1d4e3a9823e8f531d543d491dea3a308047664773a6361dcc8c851bf86b609d28dec1f91d993cf692e85529dd7042c09d4ecd8de24a4a762d22b01053af657a8ba69d63045425647838f06154a060c6770d1102f6060800301793a8e01b80830e160f5274dceeb0aa53a4e5e68483178d204e414881297871e7469d4bb98cc2448a1bdc37b070e0dc45e1437b97720dec5e94e8f97c22eec1bb8bc49d1300dc02b86a719c7338c0414e85840606b273ec0410c7a4732405c143257500062d785cd100e202c8ce879d00020f625c6cb8d07162d6a717c63d01fe0ae270bd2a107b138469d083d89c172d7c1ca8a8a9c0b03fc59a484d877e2132186c3c5061937fe0fd92e0997b024465e4df580824f4a6f6c2dd276137a624292f290934d34424489183ea224218ec591063937962ce85fc9bc300f49e94ddb8b1e49621a1c3050685376601c93b89baf00f496d4d838756360a6eac0cd25bd374629b92b89b63165c6d8430186020d0a332c0350cc9345e12b8d168e83010c3a0435187020d426e7c1f325a120ce0fa883290730efc41c48178412205a023c0470f69370e08d881e9b7b) (ReplayFast.packedGroup 6 0xc22584491a7d000e2c585430a7e14f41e887950f2e46a43e0849119fe10343cc841d0836000c047809b0aca324c2c58d4b1a7215b425a8d09253209d46aa82e7206e17248e64d098a7e150429e8ca29927150c2d0856d0a7e15046c3827504e64a6423b8c9299ff168467f8d9f1b66520ca3b4cfb99fe116c67d4cff8a7e150429e8cfb19fe10946514cff8a86150429e8c9499f7150429e8c7e897701a42c584bb19f600f46a58cfe99f712ec67d4cff8b4212bc6d34cfb8b42342225bc4b7092112ee03484bb0b16010c6a58819895e34e225dc58b0086352c22583d91b6651dc3ca879f0c4e46a43a7879910323a6430085310a7e14f425d8d6b102e02b429b8afc9033115c30047998a8614fc75f41cb80d2072c2cc8798856b18f416e82b48f33162c67d88191d8611243cc80eb1a8920662c580371a9612bc75d41cb839601a238fc2870549072e6bf8cff1b6651dc2cc8d7f1b621e543cf874f0e4e46a403b81cb1af2162c0218d4b096a3aea0e5c6c70a8614fc0df81cb0d76205c31688190e3e03b4421827b015209fc3f38dfd083a395c70a8355244e3a826bfc5990b4236ba67fc44b19fd352e1eb926b094133fe2cc8d448f33150c29e8493096f1e641e844a18c7614fc2a084a087d718ec29f85410f961282034c069096e0fac74044b780d2130c6a5844d1d8d01a67488e8100d235fc67f87c5096e352a765c54116c533fe7658cff0a8614f4a3e4db78a8615046db4ecb9d2210147404e9180d235fc02085430a8214f4a4083d90aaa163c76583fd08123a4467f83e91a961e9407587c3092552062a1853d2901520e31380e1054d52063cb92658f82124c070926509213afe049841c896f14fc29e86fd0fda128c75f84b71d8e51fe0ca852a894714fc2a08101094551ee37b936480d301a4a3d4db38a8614f4a40406987d651fc6d9806919fe150c29e8db10f2e1f04a3ed47d092501a603483eb8896352a034c04528fe36cc2a1853d1b621e543cb86f70f82124c070808d0a861504028806907d63a42a40cdb10f32124aa3bc5430a7a51daa3fd47f27b233faa3fc04b0a8614f4a3e8d4b0896124c3e087971a761ed4765547d81d6352aa3dc4cb1d0151e632282b6a57700c40414f0ba5763c2c27152598dda1542911c61b24464bf207dc0fd01f603fc92c535f83ee01fc8dd4e19814a38627c2cf5f05ba3e1297ac35d25e90b2e32882ca8ca716549af464f8ca6193c36e54779b621e642485193a3260d4a93bc4990f331f0c3cc4d3d8c92191c36e419d83e20e54056819c89531a5c254464183fa0e2c8c84629825e04d49234291819a0a422a9c6f104020eec3c588290cea1a243c787f90aa6050c93b86750de2080429e83a5090618a40a283bb0f161e1c39587d90ffe337c99e93230c8213a408080591a79469e3c5878f0fb21fe499e819b1cca469c40440f183fa03c2946c6750d1103c694680f0a8eb01fc93bd31324ee479aa39c6ed03fe123c2a944f38c2a0eac29f878b0f1e1e1c3ec8d830ffe13cc2705471808e03daa37c3af069233c66788d8ea60b0e5c982546d8b721b72a35c21305394b3e967833ea8d307f48c853ab8afe15c42fe53a9a7520ed2948c60d28254a262b585750bf948365cf93ab17611da690683ba851f07c41ca80ad034108862f385fc837b0804948412b86e60974377860f02560a3c0de81c3251104ae3b487670efa1e1c1a981b9251d04961108078800b04ac00281248bb316642ba85d8a8cf343410f5465838611b2884c10101fe4422a31c3771511518656c8c33070231725a3ca8b16be0e045a3545f8dda1b8c6384cb995ba32b6636851f18c92c166568cb90a3e2c129fdc6e927f550060fb9400a4370be490d53ef8dce4fba345c67b0d150c7601a831c92331a5c48c470b8b7a1c2a4dec543137946ae1e491aaa3d714cc8f544118b5a10423b8c20f0ee14c5636f9314a5c70ec497152bfa3164afaa2ec6250c360a8aa2dd143213a095482954598dd2153aa2bcf9321a609ec8295455a146095482d5453889e11247c9509fa13e452412a905697bb2f545ed848317b950665e2941915455146834944f9f4e09ec872544da44e116aa25d0a72893418c12a915ea88f057493b83b2a867019c2db45298a521fac3cc4fb788863eda930c27b21c140de2cb8dbb808636ea80fd26116453d6e7ae843d1eb53d4e7a9827d203d3dde81b827904fe3dda856d167215a09548355411a14a417412a9152a573131c18b506f80c2090a7efd06f216209548b94ee99ed23d6412a8fb0824f5044244812682af09ec0ab47158f821c52767cecf1dd2066412c94349dd3508c774943f03263f541298fde8e0f1bb438392b89de33bc4a19825904a642fa93fd27f282949c637692710c5d47662c8805923b1338e0188ce2a4c3498458d541196ce120c5b04c359e3a425412b9120959f2b3c61a527fa4fe5042a09d413251d510e1009442a88b2d640f98a94a88707d45454ee39dc63bf2a09d27f2825374e04d8dd2a06f40dc13e8f589ec709fc13c8f629dab09e476a4f0da0ba11148304ef19e1a3bf412a8f409dc73c0477b8ed11dc620c4778544189062a92a1fcf6104a63dc2a1ecf6504f64222a1cd4391da250ee13e8eeea87350dc13d8f02a86f3b4c12a8ee0a86b3d8412b8f52a867420c12b902ca5d3)) (q (ReplayFast.packedGroup 6 0x1c6c57bc0bb132b03ac75644078412101c57b8e77077e010c2cb8cc119f2331c74f89951a8232a40718093088a20641ea927d00a2015c0928d191bb9331e71f8994998333041ff8e8c998326542038cc1024a018403c8af71cee010c71f8e9f1d5a10f422f85df239e2022660cd41195309ec6fd8ca38bd62b0a57cc4d51aed2bde2648407880e26566fd827b1a811eb621e87ad1b611dbe21e9036880f3b2441d85951c7e3a7c57c8995103200fc1738d41012617ac2038e771bc21e543cf876d0e9e328c11188371bba2b0c12a8078880f17ac173803f103238fc74f83c310761654104854715ee1d1411184071bba48ec41b8e8d19461dbc37f8059080a33e2203c25504a601e42038cf895ef38fc74f83c30eda1bd465188371bba018402b8af699470d341aa82b91c2532566f08823284926566bb85eb132a01e42cc86350bfe38fc265845a983716546fc94249827015c1298ea2932b17044ca4af99caa09fc6a04ac38b3218d42fe4819820203fc40c4a0b80f2096412a8cf9024a3b244ca82e725d2101473b499581c6350241dc63d0c762066709936b1d7120562449258876f1b941db878b26021e223e3c63b094d1ebe2cf91ec8ea71ebc2ab85550ea6098a3d7d1890f5e1d142ae91a304c51f162c882590cca4b5468847afa4f24622360c52503ea48ba34bd47323d25052316cb510de22d9a254c17f0f89000e29e80030a86150464a442d95861ab20e3c4fb0e7e143a001c003038e342436584b3098a4ccc687853d159e150457c869719510e7623987af0ead0e4e2b98602838f150429e8ca9038e14f42a08995132e14fc6518003072632941ce842d095210942ce8cb318261aea216c5410a7a0e4c6528c7f091a282c06a87c70a7a15041c9853f1946000c21686238b3a17ea1cec53f0a7a15046518623073a109463f848d14160fc420d439d8a7e14f42a08ca30c5a000a1c9c1c70a7a15044ca89970a7e328c001859d07262be448c81770d761b041ce857500061b1e2ce86028d83186c0e983f108f11aee27d8589085a143a1cecdd1257d0e4e0e3853d0a820e741c98697a70a150429e853f1946000c729852718fe1094316c4b30d2d0e4e29e8541000614fc651861b030a0e4c2ce81c7132a265c94c929b085a4e342c441c78a7a150429f8ca30a6632a457c81c7073b0e545f541c7800614f42a0853f194614cc3168af90a6231fc65485130cb61b040e386bb0d5e20f439b93411416035440c43938a8214f457c8ca90a7e328c29d866b0c8e34f460d91e507260e74663462d8a8214f465480030a26196c36086bb194a1aac41d881516f6330436386bb0b9218b2649c1810d3e0da2561c83f0f22464240cc61b0eae167422b93ac8f9b275c2468b848f8f1d5c3e3861b269d1cfe1e5859d0e7d1f1e2ce80028f8b05ec01647af83b611c428847698bd210da362c47308ea1b4456146978a12142c3688c12837f060495640038006150429e81be89f71a5c34d8588892f186c3ab41bf994e150429e8c5f0d8a06fc35d87688847164c6eb441b81aa11e21f5c44b039700f41ec406985261c2a001c3eb0836000c22d843b00d2072c6938e670f321ecc37e84a1095e39c20e5c3eb0836000c22d843b00d216341e887950f96128440c84bb09f5000e1f5843b00d2163400185430a7a17a40e583d10f2e1f0424b41cb80d20fac20d84570bd210ec001853f0a7a349c73a87af1cbe0ffc67684230f7e1f143e587ed094214ac0e58e708f5f150c29e8db70f4a1f0c24bc4910c4e17f220dc3eb0876116422a841b00d1108e2a1853d092d106e29f853d099612c420d87cf094234e475b8e991ae61e640ca87b30fda14aa20dc5430a7e14f43d884231a5e107420d808f1a264bf4277847725323262211c7eb0f6214fc29e87991d3a51fc6b543eb87d6108a3d1c5e70bd2142239fc5e90b1113663e187a487d701a426c83f7098612c474583eb1d6d136603485410a7a0fdc2588c7f089a34e425087cd0f4636dc695449781d6124a211c497084512ee01e84d90f31125e0018497089610f425d44fb895e3a6225dd3ad1a5d12de31986dc892f01a42c685430a7a180431384b68847349c00184230f7e46a424b84410975125e3cc84ba8847000c24b80eb19da4f646cc8423239613ea24bc5430a7a125c2498627088217fc2f48e6689f7000c9db8df1083612ee9d68e668847000c034842304f64edc6f844238e7e391467d84bb089a39d220dc5430a7e026c2f0842287d736dc3d386fd0941000e2cf80690006324c3d78d270882399c20d84fb1ce216846cc85991cf6391439f83eb0e8913ee27d8d088837166473d85a11b32349c2208e67087615b42a1853d0c02189c20d84bb016209ec24b8df10f7e029469683eb1ce1106e31385430a7a1d143a686f70f8e36dc20d84968f5f324c00180691a4e1ebc72285a11b32166473d85430a7a1cfc3a2874d0dee1f1c6db84930837106c72f4cfb8a822f5a3d7c5a11b321ebc69385430a7a12ec3a2874d23521f1c24886270f32180422b8e668977205c25d47af8b4236642cc8e7b0f5e399c22b8d2704f637c405293b31b96095476547af8f5e1e6469347af8a8614f493287ae897735940d584ba9927000c73a8cfb089a349a25dc4f11c49106e07583ff19d9072e0ca84b51ac9000e03481cb0976) (ReplayFast.packedGroup 6 0x33fe1e483cb01be11ea67dc3c90796186c23d4cf98c3611ca676c177231533ae802900b09ce4022660ccc116cd067e0cf831897732c5c5938b2517722c420c1c017002a06940c14cd388ae1d5a663c3812779330654692eb16d932a615e834a98830ddc9394c3f814610e2280c50109ad17962f285e70db930f60a09312986f4bac4df4be18b2e378a4e4c38913912eee182834a976731048ae914f089e3e8a5cecb21162e2a149758b2695a32b4461b456d8ada4dc2218c0d908612e560a1815d23a6137a525c03d14952e4e04980ba9723120462b4b2f89022dca596c5930b1e452a595c63d057100062c780009653450c2258f9896273d542259052961f00f457cc58f0b5e385a333c6671f4d10c6218875695ef3d840ca8fd4958f165c9b74713807a024405d87130e36468c3cf82630aae0f62144c041089e0a241ec4a8981fe0a22535c143259a4cf252ac14326724cf2523c61b27e5282e06a849693e33e8c93090628f7707fc97944878cea050c243860d018e11b43dd84e08beb166c9024273814a17d413949bba7a613824cac141271632820d0c51f034123fe14c91f491eb16549dd48db8752050439d4889911229f4531847f14d5222652a8a46907707641b447e38a2a103c3f1481b8cf60cf419f82c106951f8e2a887e309f1206637493e0902f095c34442c38d320b0a3dad28923c51b8637092728efb015c2c793928eef1de440d426f84de02749f2474b85da0d2a3a4c889110e00b238bc15b03f24bba37fc10728f11bee7b6843d1ed5199e8ad844122bd17ee2fd926720f117ee220844b20d912f695b81ea872716041c9434386863e347c9843d1f210d0e1a191290882449a1a1c44b28150c06225803d07b20abe4f880b8847b227c22d423b84762f841bb8bba84770e2c1b98c3c8473165c2c8912e844b163ca1740b7807608943a480b6846b15fc2b885fa843f0854a3541e7857e0cda0ead2e50359045e0ea8d97075e0c040f3821f1a4a377c01d823b1ac608d4703935105ce045c5ce4235899e0ebc16d823504722e7211dc1d51b2e349401d8ddf03ce087c18084cf075a0ebc9318e07046a08e45ce82dd1cfe0d0c711423984160abc1558233047623eca334235875e0ec45c882ab1725087e69282d303aa365c1d8803b043e08949aa8dac843f087c703823501fe358c37f821f1c0e0c041a78e4305fa388a11ac74503aa365c01d8ddf075e08e447f83b11726133c10586f5046a2c4a11cc21f1c0e0c040ea8d97099e0ec41578e23097a390c17e82ff1ac608f473f803f1bbe205c3a2823911ea08cc46d4239899e082c1d886f5047608e458744bd8e2e0c0210fc21f1ac60bb4711421f875e0b4c08b8b1303aa365c26783b1043d045e0ea8d97099e0ec408b821f84aa0a8c31a8e78822f0ebc1d681171cde0f140ea8d97099e396c01d8ddf0202082c1d8821f0e8a1bd411d8b0e86030c0426783ad0762079c5ca823316290c061d683af1766079e0ea8d9726da4e520eace23097a381c1808d630cce0bec72181e703aa077469281ad03261bec38bc34f0dff4db46f746fb899e0eb41d78a8904662b1a333c3b10542470c8fb44bda6b6388a0f3ce2303ce4d6c70341e7897a133c1d681e703aa0ec437d866716591bee37d8e23099e079c0ea83b105560a84a388e7904ae2cbc5948b0f05f60dcc72146fb899e079c0ea83af07622cac333c257054251c473c44bda7b233aa203c039032602fa1f3c5af0b990be60fc81fd1375040e3c588290fb21cac10086970dd24cf40a1928d167e51d4989858d00b2469a055c1031b5602ac9ec8cf88157040c6d592131d5a3504075807701561c5c03c85471cee12f42c78ea304ae06446ee40ab9d5a040c6d5859b080e39dc25e8d41007a1bec67c80eb0cce1e7c393871b07ce1ed4114804b05a635dc40c82f9015604a237dc103008e36aa333c4071cee350401e83d3097b3ab42258d4086134f6407b420d841a024437a42f985a60efc0818dab10320be476491c90f3e1c9c09481931caa0bec71c42f990320b4c0818dab05f20c247098e55041e064c09487210dea1c5c0238cf8880f040c9098daa85ef12245f24103880e040c67c82f70812282a1f3c0bb23ae024c6fd8e3f1d3d0bde25e8e7707ce0bdc74f4653891e2dca1f3c4bd1cee0f9c2ca84c91d910f9e6a0810319f212f473b83fb1d1a194c26483e71d91194e2658d7687cf20ec203803b23121d2c408874d0e4a1d143e591a301260f041048cd30a76151c40c82e70dfe199c9b081290cd2194c030805f00ba39540f781870e061cf40e687f10efa1ddc8c7931b1bda384c1a8936b243a3ae46fd84a506aa0f9c61f44bd9a8200ec203859723121d343ce8de11d3e1bec1ec41039a8212f476481031d3e265417b8e76932b38fc6fd80910b2a00ec20389950df6234e52583d4820712f476485951a8200ec20385470126234c1298ddd24763a340818e77088a32a2081c0771a8207a40eb8547132a3ab407b844108be040a469c7170076101c8c4874d0e1e265404144bd897a1c5e2a3805700b2234a25ecd41097a1bec74f84411d591bee21d93ce897b350438b8e9f1c7e37ec0488cc11cee12f475c83c50df51c5e6a083c30126330473b86fb8df6206457c46fb8076101c10486fb0e2e2bda660c03b080e165c654c3d50f3e))) (q (q (ReplayFast.packedGroup 6 0x471c39086f70f961d0c25286111a924cf209fc3bd0382050c09f897f132649a494084a508264cfa0e2c6e303f6153c3fa88290d121a143f887e10fb21fe429e81c508a20a340ae81c902861042228c1fb0dc6153c3f8853d02b214b40e48411a3e2264a0e2d32313261a3c93481c510050a36019865d0fea1f643fc83bd078e0f2c08091c70e421c8c37b87cb0f361f1c25288390d1e4cf440180591a92398c20b86f482d707ec37183c707920f3445788c502864c4c0ac80770236135c289854f0fea20a499a8688818307ec37183c7079a05ac26b85130a9e1fd441480c1187a05740a1894882d7046c09b8159028222ca060c1fb0dc614f416983bd078e0f343ba816b0c7e0a340a086771942030498d81590d0a083c07f858d04ae16bc02b811b0066471c26b87210a2646743b687430a9e33f442787f10c264d22146c6e302d618fc3ec81fb05a60f1c1e688b310a204dc26b85130a6e153c4a387f30f6e0a34080803302521c8439186f70f961e6c252933d167e4a346ed865f1a92104423e84508c7f18fc32e8684851b14b44a4416b8eea1f640fd82d3264605ac0ac8141129105ae0fd86e30a7a0f1c1e6811b0066135c289854f0fe21ff414680fd02521c843b6816b132605b44a4884f8cee3284595868482d70ef41e583cd037e14cc45b884f116605ac9ef931a851b1f84289803307960f349348993037e14cc45b88af11664d243448ca111b64c6c14685a901fe014c12b823f02521c943aa46c1914a26cc0fd86e90d82144c2a787fd0f22244a360c8a5115626cc0fd847b078e0f3426b811b026e235c92e86e903f614f41e483cb079a22448fc89a7275e462c284895f0d8a058434683a7131e066c241899f10e226c40a18675053e09dc49a447b878e0f2c32d847b114a26cc0fd86e90d82349467689a710f2153c28a845b13091b0623d89b30dd222940fd865b11ae1b04289854f10f31fd441488788d831b040778935119220b443c48c98dd207ec1e483cb0ff222444d3918b0d8a05844c78d831157050c4cf46c18dd207ec3608879967e267a360c82d105e1fe43c8889123224ebc1ba895e88f721e426288c908f603bc97588aa88f721e426288c90dc6196c1e583cd08f614244b4823527da490c3fa87f30ffa20a441087910d8223444d2838d1a551b0696888af0d0911ee23d918b12d2196c34686c11aaa22aa487c675121d22be33a88c488f71b4434686e30a7a0f241e5816103b611ec4be852510ea234445788c5118607ec1d581430cea09da4bec68d0cb61b0411a9243071a1fd446888c510522cfa464c65b11921b8c29e83c907960f34292873510ea23440df918b0a1207ec45b816103b61a3436883a708f6230c46281430cea09dc45780ef1ab24c3213bc61504ed232637183cb079a23241ca8d4b10ea06fc6b548c987960f34360868d0d1e14244d288c925ce225243cc65b0ae215fc4be86e319da21e428b8d77134a22540fd823507164c343c587891052208496d487990f2359492182349acb1b8c3f987fd10421e446b281fb261a08d26b2cced112a1a3c6b986ae9227479c11a487999da1b8c2c185710afe15e443c8d65122535de6768517122535ce1c582348d831b0491781fb10e935ae4648d6583f61a3c2a78d639b8a1fca6aac38d0469352e1ca837f116d351630384729a8315fc21d85710c0534fe1d283ab01de24b2307c60d0c1e34e64c48cff12591c5638a84949a5f416c86d827b1f3534b637283b49a571a3c37286ae9a4b14dc4a74cfb8f22373a4bec5370c0525e60ef86dc92eb165c93d4971a33a09024b6c17506c925962cb8de092c3082401d809325a5253e2b8857f0c05249637193b090770af419c83370d9e20ea45dc1f90dd64ac231cc4e70c7109062d882408a230f241e593f0846b25f411a85111176218e1e383cb0e0f14dc22d4235846a25d43838d2727a11c1e4b88961046a25d428888bb0e0e33b44b683cb1a4e4cac4b2470792c21c1c4b885210dc615344b88521046a25d437185111176253c07789250fe21fcc3dc88211baa1ac44b2836f19f6076c0e993fc8e0f144445d853312d908d64b882350a26218c4bc80ef124a183c38342358c4e0f1c1e5845b046925e61e483cb09063492431c0ef124a183c43181ff091e49c2288c51112e1253e1e583cd0d22253a288cd2b12f21b7c28880ef124a0eac1e583cd0a7a07d4292854f0fe21fe44019349129d34ae077892507920f2c303861508e62592693c3c9079633e2692d3f112c903be9d5829f01dd25a639a896911ad34662998cec9a2750d412c943e9a1f050c4cb4d0983f648824b4c9af0a32269a49cced91daa3b42484cf851f8920ce30685588e6b1cd428f852513451cd64668517119103be07789708a2319d44b440ef81de1b8c4be40ef90c633fc4b2873512c21204288851303fe20cc07785509067218c39a89610162242239ac9710e6a14464318cff12ca121428840ef8fee1c74077451183fe0f1c1e6890912fa1b8c41987f31042144445d8ced12da145c347925f0d560e4432d8939026e135a288c5250a2120ce419932d1a111cd667f896510c625c42428513121225f42888537117514460ff86e30aa21fcc39a83cb079a0e540ce828f263a05844b6868d0a2133fe3128cfe929f253c34781bf12d934264b68ced1175) (ReplayFast.packedGroup 6 0x87c2b88621090a21722b8c47b053e238c24188ec843f184400c84530af2217414f80d3043e236447088ed0c0e1b44100857111be0dcca094571877a15c42e788e906de229c28c92848af315e400c88e08af3190422980190c22520c1a68621018e19c42bc81ff1d9919c61a686f10426085430e829d11b2076c0e98373250a4aac28980ad114e06cc336c1af026e0e6a320c01908a619041b7857111bd190622980190c22188497d878f0ff2237c1de88e917e223c2310c47b11c51846475801988a6176c14f86110c6a008400c82130422023477c461188a6176c14f861110d60a7c23d886908fa219414f83db08f600842bd80190c6a0fd4046840a8c23114c23d8611122a25bc320845308f6176c109861d042a0a740ed81d30c2219c44b781fd122a08443c48821112e01fc3368635135a3c14a1c94230c42144c0d782fd069519c62ed8453053e008400c808c8cdb114c109821512de245430e829d0186232c421871d0f1a19064d6863f8dca1902310c6e524e64b144ab83bd134118462428963130e479c4c581031115183e108821328b503c606380f08bb715cc2c085fc8b9f085c10a8d6c8b0724144bd837f129915e648b897306e6256a2b8c217042a0d941b381db0da2087a2a6c2110426344ca1b8ed088f7037c312821e88a70e4c499857112520ef4490869108a60e6c2bc853512461b9423d854d23221e24410878b0fb204dc43e83db0b06196c356458389ae126c4939323125d15c649985710a2e24aa2b8c933124611ec2b8457f8a3e4b122bcc8ad1266114c1cf83bd1252248c23d851f0ae34b142a6c92303f221f2229c92b126611ec49192fb0f122084378854d115a085c10a8525063e114c34683668a9b11ec47982110ae6160410982a112662b0c2fe83930c662374495942301e614442a6924919a624a428b90668a9b0a841c980270a6e0f6c99d81770479144610984f51ece09547d344f58426085413d908b04aa439224ed2611f4511ee4798923071624ca230c2170422459483382dd22010ef60c083bc88a72484456893303e60dd434892c688a3188414e44138d6a1adc359441183ea463a162c2c506d9103e6458c7d0906323a1f2d28d0bb64cf21e6c29305450f2e8e783d8879316bc2c882550b9d0f1e12b902a877b085c10a869f06d90c7e29286b0851b332c1d942778b260f5a0dec6f1037908d606384852336066a0e4c6e30a9d07160dc91928387150c13b41c18b92483a0b5c1f9282905a67b18f52827f0f9424f91f2823f07ec79e40ef890620ca060c143117500ae92d9458801f4c448da831e800f003c48f8007001e250c4d988a51156160c2b8866d078e0f3411a86eb03f20e0c8c88a6f0f1e046c3fc84d70a26490c4d7401ba18e0b74878400f800e08d4060800f110207e4986878f0ff224f4921851725d624ec68c88b0801f001c11a86e5001e15c42c1866d01de227464e878f0ff2006c4688d1913564bb44d2401b80560f1c00d83cd030a047c09d8a9e81fb050c66f40ef8dca03bc07e93a923fd03f62c185710afe15e433a888e81df07e41db40c18dca160c2b8857f0af223f443d86b9121e4e0a014c1fb2789003e11a8387071623f2003c94f000e003c43188cc80470e5c613400f800e26bc0038d41113226ac4c0800f10da008c49685111312033430a80288047003c43686df07960f3467f80ef13120e346e785430f0e1e24410829f1352183c06089a3037e256401193488183147c92f400f9a1e0f1c1e4800f00521b0c30789a91a4e262430a892d01de0e3490f92510b8201dc20540298dbe07bc6878d3f07960f3401489a30a62462c28481610d1a47844cb40298dbe07bc6878d3f0a7e1a3c0b381cd1006008e33a8996801f031c0628d38800f1b0400385250dc607d42a787fd0f22373c11a40078d821b8c23d802b004600a41e3801b079a001c43a813709ae144c29b85330e922254347800f111a11f4207854d0fe21ee43f08dd5250221fc0e192a31136030414f885881831b8c2a687f30f6e114c43d400f913a14f42c185710afe15e41e483cb19fe21fc1d58511111e216433a81ff0a9e03043f840078d8211ec1e383cd000e234409b84d70a2614dc2998983134a266c0fd86e30a9e1fc43dc87f50e561a3c0a1800f0d8603f44c6847d0fc6103ca3240fd8a2221bc989400f8dc6153c3fa87d90d1e1fc429e83c90796138424e800f131a33fc49883ab018335143ff400f85a611f420783c70796460c80a941b22d5001e0fd86c10dc611ec29e83c707920f2c1e680070e521cac3eb87f523f2153c28984d7026e22bc39a81bf0d8a22dc461934908c24cf4462400783f61b04371847b05a60ef41e383c907960f34060816b026e135c28985370a66153c3fa87f110521f8400386710ce619d442a897f1326003c343865f027e4c4c0ac803301fa1c8439186f70e861e6c20983d726c645a207ec129238e05a4934400f8d7a07ec371854f0fe6208434086aa800f07ec371854f0fea20a43ec83c707961a2407e8007001e082c107885710aa214c0a1852d267a4c4c09487210e461bdc3cd8d491072103c88390af0646449a07ec6e303f6153c3fa88290d0a197c32e86890fe21f843ec83bd038a1afc2d4813f2626056401981c1264625fc4c9926909ea03f4209926d0251070601985a90202)) (q (ReplayFast.packedGroup 6 0x841504161884a0582010c16d03860c3400c828700420a8a186c12b06de0e5c1de88a9123a24443108904804304ac010839e84bb0efc1f5803d24f908de7fe82551f99070e00c828702560a8c1508021074505b60b681c2840f03fc31e877083870064143812b040e0a8c1508021046e09741cf8019050e0a841518021069a0ef434081c30af1097610982150422423c7818eee846f006412e8287040e0a8415180210422084c186827b0af2344c2a68573046e0ef40e1430d840e006414382a1054600841869159039e15fc1098217042a0db43678585867e0d222bfc39f025515e6095836f110621cc44283bd03e622842bf8892861b006412e828702560a84151802106de084403b8579046e0ef40e188731142224c31088848387006414382a105460ffc6de807700420eac10b8213061a0d240e1813d02860cfc4c3899d12ce264433786150dca316435c41c382560dbc00c83ab0b0a183c33a897b12d622e44b186850dbe059c0f781c2861b01dc095836f061a25dc307c1f9288d1616095836f133a4ad44b3430d8286266211bc12b06de254c441894d0286492c3788956840f006410b8211040e084c10a8f050d861014307858505a640fc81990231eaa4164826825f04ba08dc1df858f07d60c343ca90550e8612cc31e8d2e8b0b084c1088f050c1e101436180190b0a085c10882070426085481f903320463d5482c904d04be08dc90c83bf0b1e34bc1f5863d247d0086010839307b614dc101812b004e0ffc6de823d02ee0ef433647238a1a08f2370c03d07a51b162678db903d51b0e10982150d7e1b0613d908904aa436235fcf6504aa3e622bdd43d204507760ee8978804305b4643857b00420fd420583db0725104e0fa84128d730e2c69646b781aa334a25dc44509751a5e1008696858b05e416246b5807623d2112c59704490be610082f883cf05340f346b388aa1eba30fc6f128bd10c630f84308ce7000c6b74671800639aa308c00319e9173e0018eae8b07000c7554581800638ca2bcc0031b4515ce0018d328a23000c74a44f980063a9a27ac0031d65118600382870032491a209c6e3252d0ee60fd9314876b14c495f43518086213218fc03b26f10a0e12c91d8843f07bc8c7419d81ba4ffa0b6c5811585058606a875682bf050c472412b80320a1c150815f02560c7c3598351003205b40ce825d02c2176a0cec8b50a4a255a0b6c8b90a4a25ba0b0c6b302be04ac2888393063e160c1a880190dca0ed43c387670ef629d49418951264a23020afc12b0a26160c3598351003208442c0821502be0974348903508a64cec0b08f7506a62b0c27a877b11d623843c383b882bf006418f812b0a260a1c4ab867102ee4cec150412b87260d440ce831f02be253409585830d6608440b681c5a0ce09ec7d2419d863e057c4a6812b0b061acc10a90e3072605b629a895712aa0804962415f8b061acc1a88019042215cc2c0821504ba15e481a90e30bfa0e4c22c862708763dd486e8ac309ea165c87285af254236c2095c31f0b061acc1a88019025622e445a825d0d221b9462081c5258d04ae095831f0b061acc1a8801902be253412e8165264a1e043bf877b0e6e1dac41a819d0dc221844b9821f0c21057e1a880190d66373c3c387670f121d7c3bd932502da20843c787370506160c35984130cb60c7c1a8821120ce118413d815f126d0a0e09585310725087e06a9249072505b6095831f0b060d4400c85730b0229d44a882830bfa0e4c941821e82570d443598583063e173c00c88b9118e22d4347825d24ea05b409587810efe1dec46787850ed61e1c27c8a750ce6103450588c08b9f0c7c2c186b306a200642e7896b12aa1b949e045cf863e160c359835100321a3c0b385cf129a097499287810efe1dec39b87850ed620d40ce84f90dc2218420689731416184653a89628b9f160c30886b28a231ad429285ce863f144435986e5042e08541b283670d1a05d41de8583063e1ac441f87911a590c7e37283b50f12208418f86b5918e145c465431f8d620c7c2e7c51f134114462e789450b060d4400c82110b02084c56188e10466144481245838d660d4410b821507160e542c1896d11711ace1a88217042a25ec3598373071225744b688d48d670d4400c82110b02085447886b30466252c2e7895d04ba40d412a8ac321c91ace1a8821104260854357d025211609ec7b346ab9a1a0c72342c68d0d1e1a449e346818a8214fc4c846738dca51a46e7885a82bf085c108815f0826046c990464180063932229c019050e0a821a8c3510c8200641438905123a23644548901122a1b941bb92fb0f0e1d9c2ed82a108a60a444858dbd07fe321a229c7670032084410a8673206a114c53a82551e26242c87284011b7919ce00c890d122a14f42c285730b0215ec14593490cea1ae2338c95d0a2e25521a8c641030a365448e82170422241448089150dca373c34881650a4a1e3c3c387890e6e1dec4108c1706a21abc08d82df0cb60c5c47c4641923a085c10a836502ea22a4320838d1209190610b821506ca05d41de8905122222a4310c51f0c2307cc96245cf842e084c10a836706ca1b3c65b45798032084c10a825d06fe422a2b8c1430dc619d494993130d524dea229c2110426085484582532069087e45a80ad10bd006622980190c22) (q (ReplayFast.packedGroup 6 0x26468e405b832210cc21d883f18f201e404c885f1c4e163c02d80e51b2236ec16982db1852380a072c099096638dc080885f01ca026436c81e5107e0494118833d086610ec03c885f1c4e21543cf8727008238840cb812905a60b5c1178e0280b720fc03c809900b60644092825527b236420c8c83f18f2026442f8e27068a39049b5830880b720fc03c809910be151c67382570322016a24fc83f084b038c68e442185be49321a2c4330a264ca2190d1a90f960c82186c01d25f90c2670188311a390b3e1678041006e336a167cd67006633ba072c4330a2615142a380e4851315bc21042618bea370a116c0ff016f06541444099813202dc21983db0a8e48ec205818f8b6618d48f140b788660f6c04c82310a26102409280b709ae046c42c40b7813208c4204812500ce10cc1ed849b096a31e403c84330a2607a40eb85450a8e116c11e82d91c7e00540478195011a0384184842510ae19841868c9b016d02661a282611b7201e411685450a5e31e424f82550f0a063c04c93dd07fe0b3a24fc2610a5e31e41a2849f00f21614116859d0ac2161c0c7c43307b621949b5818e8ac316141168261068a127c297859d0a26075c0ef81b118f215845638587947602622b0c43307b6391c0cb82e1150d14be13085610b0913de28b8a92893f09846dc807908660f6c2c2822d05a60c141778c79031e0954259849e831f10cc21d85131b36362c0c7858f07a20104544449f88660f6c21d8865100216446dd8587032e391a1a2c58505fe079436c92190c9a0cfc1a242618b0a08ac13042cf88660f6c21d85450a8e36146a78d9b1b5236746d2820b00820efc080806107a61e5437b86f50e1a023c44f8da084c309841fe858509661334116851303ae077c0d8849f1a9e36a46ce8da5031e219404c84f70c9a0b3c6d0449f84c210241fe8585096613342e0865b045a10cc21d85d11b621e5437b849f0d0e4d143ed838f0a5d1f6e6b08dc71c9e392404c870d0c9a0b3c725452f886610ec9a28db10f361fb43ca86f70b2e0b841c88d531ad2336c6b8852f00c21cbc24293928d0f21a4170886a893f10cc21d8db10f3e1c9c021851303ae077c0d88545127e2b1c343886910d620b40cb87dd142e2afc55e8129093e4c8a2e8c51303ae077c0d8843307b614ec2a285471992359c6e68e731c8e39846778e6d05c2065c129893f15762b0450b8abf0ba21a1c231854b09d64f52130c40907fa161425984cd08660f6c116851303ae077c16982ef05fe06c443282090fb6359c6e68e731c8e38247308cef1cda00fc40083c5032e191403084f704a604a473487211c7e46743b686f51be649bc13082b88fb710cc21d8db100862b1c3cf872710d221ac40087da90d7371c1298ce890d3354c1298cda90cb10cc1ed843b0a26353c6cd8da9031e218e0808861808229b409445858b0a079436c83490e960cfa357c0eb11a5161636c81e510be144c26b936b0b0919862a2866127ba1abc6ba485f87b610ca42ec59505ba509a42dce691c7e37ca2d2c63b0c7a16946d4485981c60b6242bc5131b6a366c68580e3023620c426b85a5a6d6362a2d1c0250959039611e801501c908be2d1864d26b20b32116c5a50db207941178dc30b0a144c2a293dd05d608b426b48558b1e01041ec422f8db20794117885385d61612427d1c90082341a41fc6350f6908be2cd84330a2615142a3822d045e005411e47858462334412b8cdc8c7f0e94063863f03fa35f2279c1f90f0910ce2798433109e304428981d703be29dc41f484f909e16749ce82d32431213e21984f30a8a151c9e6883f16ce0b4c2a2843309e632145ed8513043628e46d084e71b524dac25a8660874f0e9c0669317258113ce41f85450866213c27984330a8a210a428ca050a2e27fa279c513086618044298d4d04021ba42a2854714720d2c6c8885117ae2f545ec8a350cea050ca3a89e3053e2e6427991e690a3080437485450a8e086c8f38c0d181e302c52286750286040c279885090a710cc2a2884c90a32fe414f89ec909f4c7c648484d9892145c628484396da145c5b2482b9056298241fc4330a8a20cc6468c850a3e2baa419c81515e2145c57448158a32149464447e38f5e3052357cec105ce36a2330c6611b02353c16e8d5a8cc3299470d82db1b6910ce3f185470a8a1abc21986608fe7015c02c80c88d5f1abc3f1c43f088e34d2357c5e90cc33a5c2268d308a032e243308b86884b16342c88db487c313f4280416982d21aba1dac177076a0f8421244b78c6e12da3dbc5f70bf215320dbc1810d3e4f241b48273036e06fa3d7d3b91822146c60e47a985ce3faa3c2c14314dd17460a081430ba11dfe01088d88eeb14d40bb860480db01c4036428f8a3e0a3a3b8c52110291dae10185370d0a06ba3afc61916a91d2606e802c8e6f4e3c1f647358202129a361c02111c1174e255802c8ba31ea412045558ba615542e846bb8b6a51b2212c537084a116a0e3d4091421001e00381c68d73001c35d44fb800e13ea254c0070951075600381d48c53001c3144685800e4b92340c007255d19b60038cb28cb3001c32c4621800e301a30bc0072661185600392d68b13001c8f5457f800e185a2bcc007233100b6003802c8a9b001c2c443bd88ae4f32186c03d07ae113c15741c38286183a010c019050e) (ReplayFast.packedGroup 6 0x11c02d80ab098e3412023c1e900b602ac23480c5024e4f640eb81b9017e010403c81470bbe1e5437b80c5013232fc0dc80bf008201e40a385df0f2e1f043cd88110f2a46a437b858f012a011c0c880c9024a117c6da83ed0b4a0024005805f00ba506c334841d10c21724492849083af06e405f804100f2051c2ef87970f821e7c3a7879523521bdc04a8047079e064402d82550f420324092845f07da0024005805f00ba1eb420e88610aca059c16c80ad092a124c31585c92836335c425412780f2011c1178da104aa049409380791b7202fc02081470bbe1e543b683cf018a06446e082d904fe09ec7258df70bd6158c41b8e0d069a38ba0a3c0bf0372112c21e81df1a61049e02d80ab0a8a151c1de8ea4808f02fc020804703d201e42c783d6808f049c02381270f2a1bdc0a381b9018a016c05585450a8e08bc6da8125077a368404cc70d07fe3672023c0c5008e051c04c8db4824f07a40a387970df20b5c15280bf0b261e5437b81b900b602ac2a2854700f202549128e650d0608bc65f83bd1b42049c22f84af0a6e0fa41f68b7316e236a454784db03ad0b5e1ff80c4854b051c06293d91b3906e605f80c5081201e42c783ff1d0e333c03b819100b602ac29d84c71ae201041a284c5095e0f5c75a8ea90f2a1e7c3cd863b02021bdc3e58727102212943e38129284a136c0b381ef02ba1ca43f08703252a01742338808828f051c05f41579412055663e8a03090a322a05fc2d700b606e46948155087602fc06283ff1cc239b40ef8e6908be06440f48079161600e41178d9b02ae03841a3827b1be60a941514347a6ee192a152c05b0a8e0a4c6e6825516e605145a9415780b634a40f480791cda08bc6cd8b0b017e03141ff8e6103be39a422f80991d06151c152828702ae37cc1498dcd04aa2dd432989d4845f4f6406241e9881203120dcc0bf018a0ffc7308e6d03be39a422f8d290a8e03142208c7b081201e45b085c9081d02fe06283ff1cc239b431a807927b2366c69485dd03be39a4220815508be33240c885450a8e06e45f2864b17c62fa43a2874d0dc61bdc38c8809017e017c0ebc05d276106e602d86351616046c06283ff1cc239b49ec8d9b1a5217740ef8e6908820554313845f101e15142a3827b04fe06e42488c9918ae327c3e492c50e3607f40f980b88373016c0eb85450a8e186462a8c5d0dc61a3c358883d106a1fe43bd854f037247ec0fd83532616293a0efc05b08d202aa0aac0930122216a0a3c191158d0316062805b0156077c11780c503be3374685814700f20ff46ce805901ca353c1df8031197e064402d80ab03d2075c2a384c5095e36d46d485930b4a09dc080925528361e543cf879b041a05543e587271022362495984a7238e509471f81670d1e1b7c6d08da501ee024c4de80eb10ce1bd20a3c0e51a9e0f3c1df8031197e064402d80ab0fe6163c2108155068e1314257843b07ae36d46d487950f3e1e6c2d2810123521f2c393881128364acc25386690252083434181670d1e362471f8da101261bd42b3820b083e26f40a341df832210cc231883f03bd118e23182d701ca359a231c433006a08240c8805b015615142a383bd05ae34a473483c3012613142578e831ce61654080846300f21fcc355446380b602ac2a38545077a39a41e1819107fa398402c896104f6328c6f9443380b602ac21984c319dd10ce66c819103d2075c219879f0e9e25d43d0827b19c217ac561807919a20a4c07b82a08867016c055896508d233ca1a3c19100b602ac2a28d9b095e20e46d4879f02021c9c1a381288843064402d80ab1b36163c92a8da909724dac6da80e71b150d160c8805b0156495475484b926d63ad40738e0e859f07ec33a87e484c31d1c37c8e6483bf01e40a9c259158d0316062805b095e02aa073c593084103160ef8e370132077c720863b19ce064402d80ab0a76130c2638e271abe0b3c2c991cd04ee04043ca879f0f362f048ce87cb0e4e20440aa8735256604a433481670dbe039c1f18d1507ca4cf412b80570d4e345c3ef9393018a236a073c05b015615140c8809903be390431d84c31c4e164c67384c7059e09dc3cd88110cd2357c080879f0e4e04a40c2853908761e543e58735239a1b7c0b392b30cea2f040a981550f2e1f04715840b1986016c29d85c10d1238d441687f9039a153c0738463092507962428b5283bf0d1440f807904c2064402d80ab0a7615142a383bd27b6130c16782d903be0efc2c784c5095e07943f988390f2a1e7c8d487cb0e4e10cc6628e4b1cba394422280930c76040464a91c70f8e4acc427941b0dea1b7c34781ef030e497c0a986750ace082c41e88350ffe107c064846b039910ce0c8819302522004175923683cb33a46808cf719e6376490a81e483bf075c0ef81ad0a8e151402d80ab077a01e40f482d91c8e33bc734819301ee39b407589bf138e095c22f875a884b03fc4304345a3660bec36981df05d60da42cd86db03d2075c9168635002a17649228275053a03dc15241918ff60642184c18507450b5e02d84c3015508be2618d9a83cb163c6fa4191813239040c88d9105ce127a0c8c19105a608bc0f282291b21079604c81e51c8108be2d080991c8236440f2c2e70849064616991b281cb016c26380aa8133016c26280aa80b720fc02d811b01c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f41cf46c581321b147148e3109b238b2470d0cd1f1a09ec82648df853e21ec0a892fc91bb0c54436839a91b728b45a981c316dd1b7e5b68b5116d628ac5b186df264d23666608b5091af3ccc7958ee71cfa3c5a46aca0b07e923462c88584919f425446291168ee708cc3b948cd873e0e8c465c2bd06d90cf619e8ca9067d231e02188c6855b090415687ee91930fac2259276916f22dc7e048c784aa169245ac5911169231601b858491870ca41a4485b85e2216a45ac035116923062bc83488b0b095c2c2483189220e7a0c3c831030d22ee4a085ca91730bc4436839e916f3dc426c8fbc916b096476248b385a640da454c59718251366386845f09b1229621e809b8bc2026a3e8c3a3073e0ba4436409b8136117c3e8870c8be317c4350486f914a22a4564837f15c511ae1d7854d0a1e06449c4426d9822051460141df842a09c41a581df057a21fc367850f06d209b42354361875a0d8443748b1814200b2457cb8923a22d7a433cb6723a22d42138c1df075e21741ad886683bf0ebc13881df0be62192456cb67037a2d42455c245005922a61b9838b15a9229e11d8c3106fe31420b3c389072a319c52d8bfb185a31cc62e8167075603344ca48a587120e541be8c3a88c70e54231438f87060e3c1c88ae29143179c301489d94ae31ac99e8c5e8677143c19d489b8e82306a44cc39f27c60e8a44bc0a1237d1e060dc878090f30e8c43c839e912b1f9443f832706d9224e19f86cf10b51a465a6869117110e9e5b98b4d152a150c0b283a71665223e44283a2911b1b9c344488b8fca0db2442c2bd073d0c8619080aa9107033c30a4881940e149428b8afe90ff0eb405587db818a1f6a3e9c13100591cc639887d3149121f634c836c90f74bf4369936d019e02620c1c35f09fe060a43cc2e906d921d630193b70bd2029a01ccff9227e3e4c89c8039228121ce2928ada90e310f47dd485d8be62172437c099021e0b32436c69f245521ae0dc921882a300740a848698da64d1c42e88678132219619680aa90bf011c1fa485d86ba09c242dc36d073d2166214875690af300c5288d09189d21563ba86a0909f0f6c20541cd839a0922425c50f015521263678359067520f682d903f05be3f3241ac33d067e0ba41a54833873e14e425781be903f149429641e583ca2742408cc6d18a231749958c66901f2a645af8b8927862db2400c0ab01c6143c12747fb865602aa3f9c20506920ca404c47e7a0a6413c22f90508fcb179c3edc6990a991f269038ae28f5b121462247a18b3e4eda3c2c1fb136d1e060eb84d68ef701e430c475b87620b2c8fe467b83520812287c67d0cf6153227dc4fb0952143a39ec5f101551b762f5854c82a300940a846db898e116a36cc0ab06da064433f4127824e069c0d185b28da70d6c05084ee8d77116c30046b1958e3eba357c39514b51aae0f585fc8d3b00f42d245dd9f4e3d242ee8f9c8d071a0c845468783d6180a341cfe521ca43742d785dc8cc33d247ce8fa91f02381491e8276812f190468f8f491f3a3ea47d08f810ace025a329cf471f1a218c7ca46518b4220922f2d0e10882437a2efc5e50bbd193e11884cf03220cc40f5854c8c73402c6758079190917d612786850af202622f2c38b1391177e4e1839513f1177602085a48bb33c9c1a545d19c160e241c58a9889b3136424a45b382a20262297d12305ce3fc21dec52f22c10e8681a906720c2410483283bd23420e822d5d06108be417a2d2c58f1c2d166e2c792a107d5161e9c691f48b0b015c2d793988acf3e847cf845f1f450f2e1e5870c84cb09948eb4565840605d40d7411983b6078408c456389f6141a2b0c3a324ae0c522a3c595007e4f5a2a2c03b172514ee2559332887347bc21c452f85ce401a166c1910599142e1cd8a77073d141e2f884388a0b14140ee44bd8a0e10e225cc4fb0a1d0c8627d8094807304040ca803906421c8409444b78c2e00b425684a7895210ac05344a59eaa415c0ca8fcc893f10ac285449182fa11ae0bc802c88d3028c21b4467829a0462231c3891811110e30b80f6881f3ccc075916087d3118414e42b7852609ca0e6c06f00d602620d0c03f04ee1e6c40887950eda03fc31e840f10ba46dc15b409781fe18f416f85932392213c3ca879f0f361db48d487271022381415c8dd30fce4d5c334814102ca4b2c0f786df0f0206840e680970839061e22580e78b2600f431e83c101fe472407382df07d21e543cd81ef239a061c3b688111c0a0ae433481410d221b7c35893bd1042083402e873c886700dc22586ae88434cbc0a684ac881f165c2d542f788fe0bda1f4c7e7242a09da1dec4430c710d4e022822e868b01e40a242d981be477216bc0a1013101b617392e8808f011c03642cb808e1aea152c047096d09be02382ca845f011c77541eb808e17920f4c0470979077e023826e83af011c32741b9808e34f2068c04701a106460238650828f011c8d54127808e4bfa092c047260d045602381148217011c97140e5808e4b72031c04700c5038e02392308193011c42440c5808e1a7205fc047021502ae02386dc8133011c0f54095808e193c7584079960620ca023c0e5008d016e2ae841e808f016c062804727b2353a02dc04700b6038c05f81b9089600f40c8859701ca0f643cf874f0f4209ec6518d5680b7) (ReplayFast.packedGroup 6 0x1cfc37d8319062e0c9404c48b7804e0754441939f271a18dc1a483190b3a223e301867f03d5220e1d6936d10de1efe6c98d2104f637aa37dc4a908d1199e2b7827f0df63ba22fdcf67214e232485245678ade095413f85671f8115be2fd856f1eb1159e12a827f1f6210f47de40b38cce18b446d85671e1a02cc11187450e8e467437c824107ce455a333d4110cce512424c88c90f7e3e7ca148fa08ccf15bc12a866683ab03d4013812b0112022c31084c703a921ee792914904b2415a43bc3f11b79217e439921690ab485c5af416d8766051496387871712327c6178bfd0ece05b2424c20323ee45640e780f701a2220a37fca1d028a4b1c54045cb8b1e2bcc2e546c39df23bc422684491dd115ee0e791f72402217a1afc25506be09ec45b8fb486bf43b426c90ea86770cec12a908d04f63db219dd0ef04f63f02186c44d087e11247d54277948a183c601423386be0e7c0bb920283c7018c2d9416d84660a42013c1e307b6009c13b863502da19f48ac88350b7a102a163c855073d05b6013827703c60b1c1868213042a0d2c17e836f22b2073c361816d106a23ac47886cf0c32145c43c877511d10c36013827703c617e42fb83af0a1e456441a8633039e0a7c31b91f510fe03441cf42c78bf217dc1d7830d0a1e4564163833b054a0d64908839f07360bcc3ba430d8426085c36242c78a9a456419d868b058e0e6a0f1c277075e0c342cf88a1004e0a9433e829f0af60cac8fa8331066a073c26484cb01a2078a2bdc7a10b3e228426184cb039e181443c91590c0a223c19b430d84ee009c31a840b053e1c2c9c6939f0af60d2c11582fd05d2149c18683f5141617a464387d10a7210dc2d184d6861b0ebc0a7830c8af74e3414f870b0af60fd464383a3073e0af4362d159066d15ee1d7814f039e0cdc068888e8a4f488c97e84b7803a0fd2037d38d075e3c148fa801d00de073c97e80d107460e7c42488ca861b073c068889284ef09dc1ed8349053e09dc01386350c4e102c8cb8f05061a10ec22d8273096d0c3631a8027069209dc20591971e0a18cc14f843b0c4e1adc8ac91f7039e0c34101887b096f060c47081ab0b5e15ea186c513069218dc2fc836f143e0e7c18682cb06b2131c43b430d861a1a343f286c3258e23c2186c6370c660fd418686d8894b1a7c1cf42bb8a4e2a5213bc635004e0d249c6829f04963c1431b863301c209dc15d84cf26ce33946c78e3d00ae0b4ca0e42bb8b3e2284055938d273e19fa13bc3490c6a009c31380e104ee133c6728e3d1b5a231408b4277804e0d2431a938d053e092c9cf862701c219fc15288a110ba162c2ce82bb1e0a238413b88f9023628ac5b58b67266e2d8a15dc8a10b3a162c26382779e0a060c69788e11e8a0ad413b879f0f2e1d3c37c85470b9a16bc81142b59fb21614772415f8852282a013c0f301ea18dc319829f0c6a03840af821300ce4d3495482490ad615dc071831b1142217421d802708aa115c0458869011e0094051842b01324844461832f069a12dc47081830b1e0f443ca879f0eda1c6c15a8d2f099a21ac169853b007a02e415d84a48a773e5437f8f7e857709ec05c90d7032a3f8a15ac2b5207e415431e810705750ad615a8f7f04f6430a0d5c5a50d3a010c7aa4183a1b23e6413d905882f7163c45d4027853e057c954856b269a18dc07188a10426019c12480f301ea18cc01388690092011422d81830132230c197887682bf18dc319829f00ee18d41b781ab0bee17e4362845702f6057c287883503b214ec46ec3ff0b7d14ee287846b10fe0d2c1cf82fd0c0905ee03b836f02be0ffc0d586c508ae115407a8dbd0112022c46e823d005a05ec29d850a91bb06ac362845701e603d4051815101320eb428546c5880a01dc1b7815f03560a7c319863701ea03cc01385f90bee1b142878835011615e2362c1ab08b60a7c319863701ea03cc013843b0c6a189c07083490112022c01688e507fe1b14087810910ef14dc26281e3862a0e8a013c5f90bee005400e802711c64db442e887b0156143c0a841ab880a022c04480f301ea18dc319807706de078c1d7815f10d206ac2f480a50146180c04c859d07fe36f49e688dd10cb0ebc27e886510ed237628591e5066621b243bc3af09fa02ac199836d270e23720afc6c302da21dc0af860e90d30ebc016857911ca02620d5c1e3075e022c04480f301ea18dc319829f00ee18d41b78627004e238c2f58897276e217443d92c910d2162c09e939106861b7ca2d81ab11bf425c8268255225d06ae1b780e10356427c1e887970f821264426860f105506ae1b780e10a2620cc0d5930b07a21e5c3e0849910af186442b8c508adf17ec7ad41e38116022431b863307264e340f185e90c0615bc46f8437095219fc8f2839f073614cc09b860491bf078c051863501ea237c1a488e101e601dc47a8b1302a2026468d827b1bcd23e6a29914108963e5a47ac0a306de1b7c0a8946f01311afe35f8f548c5b04f43168b51249628aa479d46f206e363a0f1c63501ea022446f83930692022c07986370c6601dc07088e3005a23941ff81e291cb1a140bc839e83c70d0c470938d06de189c36281e3021e042436f945b11ca22842c5859d062a0f441d187971a061f04289849504da086c3f348e58db202ac1cd867f0c8e0c52471c0a70d0a)) (q (ReplayFast.packedGroup 6 0x6ac88b42498a2614d40af94432889057e0af92c70c322e220afc85516b1039614f8635012e102c38581cf016617e42fb86370c66009c095854d01ca4b24073c0b3087618d40138627069209ba04bc0b30bee18dc14f8027025603d407980890116057c9a692a90492038c43b80e708b60d7c04b809906520cbc29b838f0db6131418a822e81cf15dc095827301ce09dc215809924220cbc1b240e78af212f404c40978c6e057c14f92a9004e04ac079808b01120924059934d01ea17dc071835f01320cbc194870b08ae144c320843b0db6131404b8e1d222e44648798ff101ce448a1afc57704ee13fc01681792421077e0ec80a70af1057e05985f90bee18dc3198635053e009c09581df0a1e0e9c0af430f8a6e1742157c03d055e1b82117c463071e2adc1c58ac482bf077c1d780f301ea02cc2fb85f9004e04ac28782a50112022c11784d102be18dc3198635014e115c310830f10dd077e013835f016610ec31a829f004e189c07980f5069209bc97e80a103bd057e05985f90bee10ec31b86330c6a0a7c013812b0c4e0e840af83a7a5920c3e46e887e82bf009c221830f01e603d405985f70c4e18d421d85f907420a940958089011608bc2688099027a057c047868d00ee18dc319829f014e115c2158621036e025450e8a1f07fe16fc2a6887f0c92195430785ab074e21cc5af45ab82d2082ca0884fb077e08947ab905f20ca41041e8803d00c2041c93e44d183b209dc32a833e88874db43df430f804e03cc07a829f061e0d240f3430fa5fa4b24012830e874304ac287834903db42548259121222e16bc12a81aa8363073c0d841c586fa2ada059c02703da02cc0e783a10b3e180c0e285eb0bce0dac43743a18256080c31084d1035907160e2863703da167c30183af03d617ac0598635004e0e842b3832b03cd0e860f6859f0c06009c2f580b3039e179c1b585e9271a0a7c09584c309720e84221450d86e60e24565444396622d445a48b650d2a2d9a15fc2bd06c907b69c680b30c6a0a7c013840b0e1607b47828527271a15ec101843e83db0a7c059863508161c2c9c6802703da149c2b341ed8166073c013812b069607b42e88203035a04cc096844283db009c09586350166071414f840b0e160d2c8ac81cf273e4e341d7850d067e0a9415f82ed0d1a013c742861701ee07b446c880f0576485c9638b588577148415d450d86960b4c0e786cf064e15ec0f6820311b2203c2f28317096a131c28685ab0bf62b1c5ac887322a117ee984877b16fd1796095873f098a2eca2b3d4232872423c13e8d12887f17440f3436183f24b1a0e2c027038a4db41a48e1f1bce09e46c7435386e60e2455a41e79f16412c13d90ca838b18dc9c6939f038a07562cf888e838b02cc31a840b06920a7c9c6824b016618d401386270a4e15ec0e2836104060e3a0e2c63501660a7c9c6824b1e0a009c313852711c209bc5638b12836f071487140b3880a06dc0598027053e4e3495481e7273e486407a81d501e60ebc1a986370c6618d4313843f25fa4b240508567012a14e426b45678d3e4e4221fc34b02d210fc2e8856704dd10fe1a5836083cf0a7c9c692a90166009c1a581d50c6a189c2f482730c06167c1ff8dbd03ce21bc1b0c26f11c244741a0c44b1f1509de0bf817d0d4108be1d78579005a0264089833e836f0a7c9a5802701660d040ea80f301ea01dc31b86330c6a022c20283ff1b7a0d7c11781b684df05a40c188e10b5e231c7aa903304fa412a0dbd39f243206dc13992fd259202841b083430132461c09e8c0315720e2413b41b7a73e486431381690306238469785af04de06dc0f38343118e17ec825426f8b0209bc43790f31fe2447470e8f8b030e446219dc5e906750e862d583a11f463e8421f8fa4874309ec2f2435fa6da0d2468d8e1f04fa379a19dcedb0df6077e0a880988167009c09586350c6e4e340ea888306be0c6c0ef80f301ea02fc022829f25520b4c03b86330c4e0384044802d0676282c1d085eb25920284301883b057a02642c5859f065a0da41fa91e50d1a02cc2e885fb0c73159c33345fb8bf60e241c58af08bf714e4408839515ad02ce50f8639016617ea31cc539068a01e490b8810874305a4053817f02fa14e44378405096a2ecc46c941109f622dc17683a08677075401381df01e603d44418045143e04ac0448635271a0d7c18d829f25524e7c03b85e904e61cfc37d86030132162c2cf813d07fe131c25a8dbd03ce4f34437850d0d1a0cec31c88b782d213ec825433b90de287c16982ed067618e640788d911b64a9c1d3433b82d25044856833b07a21e543b684fb208241940838b3489f70954a27433b82d216ac19d825508963e9a1afc1d503be03cc07a8027110602fc022812b011200b41a4835f099a0c421afd39f05a20c3e0be81e283cf09cc9e493cc83bf009c0ea8883053e4e34954939f01e603d431a812b0c4e0384044808b116e22ec50581df06320c3c0f3883b005a4b2443783f5014e131425493dd09920d7a0efd38d273e220c45d812b0c6a18dc95486330c4e231418b859d07ea077c262860309f6469404a886f080a0d7a2d5cf5720c61134833435f9766236431c941100820f4c3cb87c106be0cec831435f82d20d7c2d58494918b18dc1928327057a02640f582a509521a8245dc12b0bd2) (ReplayFast.packedGroup 6 0x80c1d14063804a01c48e18cf102da018c07980f500ee0094006877f07460e6c092813d04e214dc9fd8565023616242fc85f70a1e0a94346826f02ce2f3451e84f317d5018e012807102da0384006843b23860a7c9a586bf0746061405e871b0f3e03d4678839b02ea018c07986330c6e21ac0e588df08b2049c30241cb965a072a0b6c071004a470c67880f301ea01dc006877f053e0e8c1cd8175024a018c0ea816d0b0e1afca2d844b11be01242cf88750af107568e18cf1269608cc35f945b0896237c31b939f271a07520e6c00d0efe21241d140258c6a073403882c3004a484c26484c309960c540e782bd0c0a0e7a161c1cd004a01c4006829f08161c2c1618f0502222c84a109159164e0cdc28b852505e62c7c3ba8a8485870bc4362424980760d1a0e6c02501ea03cc006877f011602240e682b5053e01c41ff80770efe092495485bb075e02642bc813d054a1a3442e81df08ae10ac2858397143e0b0c5e6885f17a50b0e30786fe84e32f443078a40849318cc31b85f70bf211ac28785be839b4f64202800d0222022c04480f301ea01dc0128071001a1dfc14f83ff1b7a21a49c692a9075e05b435f945b0686113422586330c6e4e7c13980a3279a44b49c6873f10ca0262012c1cd07b600920e6c00d022201c4012840524260a7c7828cf1049616ec2b581ab91420a920afcf0519e2073c0e6402583560094006877f10920e7c1a68071053e102c38582491e0a0bc418384ed08760b4c07085f9245a005400b802f039e4bf442d88b90d1a1a643f284ad0b4e21dc994850702bd09265909421164e149428b8a85163e080c2c441ab804a102c8fb8071053e1c2c012800d022206ac782411196422c64a108521164d0096006877f04920ffc6de80f301ea01c49ec843b05a600944798116804b022404582b503c602640f48271004a04443b584c5047a129439142b58d0a20c2138c1e3013207a4087831484930ffc6de808b011203cc07a8071001a1dfc9ec807705a605b41a1833b022e4ba46c7423397322f145ef8bb50ee628d2071c4cf01c503162ba857d0cfe03120eec23303b9075e05581d707c217c2038c07107b601c42cf93b7114209241a582fd0986073c302887884df09bc5fb8bcd06c228f2137c619179228cc2968bd2849310140384211906a1b3c43c420d979a2f245e882cf146505b651a8bd7028605b2103c0a3005905b651a860f178901c6038834a82cf350c3078bd30a2e2f2a038c63505d2059c205816d053e007497e807082db0ba4103863508160a7c38582e922b24cbc1a44071839e01c414f870b23ee03440b642078c6a102c14f852707ea0a7c38581cf22b2321c0b6c8930691059e17e86370c6618d4006877f053e03d407980890116059c2fb85f907fe0d241d7886904e2143c47184570146181404c839f065216fc44a416785fe0bf431b86330116022407980f5246a0a7c1c983ff1b7a0d241d7886904e2238c2f493cd0df61f4442088650c09012e2c68584804f45c48b68fae801b009c916804b27b2073c0b6836f1d0a0a7c909863508161c2c00a92fd0b4208a4169802f002e084431380e1040e21bc2e8843b27920d9416182a905d60af43db8877095a160450f81670ca609f400690d882db009c916804b27b205b414f92130c6a102c385801525fa00bc31380e1040e10ec12485a704de1a0c2ee82b522a63cc480690ab077e015c95d8ea30e12164c106916701fe486c88142b58b4a3cac852900100ae161495d855b0b1a1c248aa820d243612cc884426f804e4f642d082290c6a484c14f840b0e1605b412485b922b209bc429912084df189c01393d90c6a484c14f840b0e1605b4070826f0b1e0ad44678f1c856b009c90993d9053e18d4205870b0b4208a412485b922b2214a137cf2b04ae4292124c02724264f6431a840b245a004c1fa8027245a012c31b93d90c6647dc10885a1040e17dc2a6921304dd081e013921327b218d420585a1245a004c9c686030bd223520b6c0270b4208a417d93d922b20a7c909863508161c2c1788337245a005427691f725fa18dc169804b005e0384124843b0bee0ad42bb85a710ee0b2c163868d0d3e141c1a68397047a057e289820708161c2c3138a1f02da057c1879028840f44bc86c914b1ffa43f489e83bf165a1784103430f84ee163c1ec817b0f2e1f0424c8495242e319c6168ae317f6318c1d480cd10310ad6013922d00264f648ac85a104520bec14f92130c6a102c38582f1066e084431b82490bee47dc02586330a9a09bc1fa400d84ee163c15782b5001a218213bd09704ae3c7a137c6b70f01092601393d923ee06ae31b85a1271a4e7c44740b3a12a0954890402781660f6c01340e784f63c4a072cf5f04fa40ea04bc27f04f23dea013c0b30bf217dc21d86370c6618d414f80270256189c04b91f722b2102c38580e50a1e0cfc15281910f6e169c1248567035618842e880e68357009c31a829f0492159c09580b323ee18cc31b81910f6e06ac42485d084930d8c96441ab8b4e1a3421d862728460924908836301cf039ca2885a50d3a00dc49c40e79f3a417413d90dc81cb0a7c31a809708161c2c05980e508b609cc07340e5853e18d404b840b01660394187870b06923c12072c635012e102c072829f0e16169c059843b004e189ca1183492242))) (q (q (ReplayFast.packedGroup 6 0x15f41cf442787e2109c2a645878bee15fe35082a48afb187400684530c6e17e42fb850f09fe21fc0c486d48aeb26dc2428a528acb11dc91d41a98352069404c455b8ad6494a089c47d17cd043e08781128aa300343004171875e15e460f809902e214e229ac535086d150e5298a590906295a29ac5ed0e7913ce2798b7c8a5b3eb4223916a8a4f1f34245848913b1056e0ad81fb26f5141e1e485911b9112f68b984bd2301140e52583ea894b129413944998086126227fc3af109512f62228fc089530b1c7b68445216d129698191b0893f0c644428314831317cc97a818904e9126601d803f1e950dde1bb8b4c88df164439c446b89065182233c4c50cd6118e39f845a88b319b423c44438e4e471a21ccb6913a6123c5b3436995da1724577433d857a0da4367833c885b2d7c4398b588827140c3f944119922313c1c68aee87874904032438f83c2206c1d3406584e20114046820d0e9601921b8c5430c7d0d4e1a9837082430e3c09040c98d9a03221a9c38306a50ee60069374876f148c40a43a983ea46b20bfc17f093d0e9e3db83a1801a114a071c23101c50e4e00682a0870b00dc469435f878625821a3c1f914dd03ee1d480fa867707ec5ca430f84ae1d42186c4770e150c1e4f987ad18950b8669b8b66859f2f6c4f18bc517aa12140de42c7a16242bc2208f68846b15fc2df421f843e4fec64886e31915087e50f823b043e311411a89f285872ca4897429f8b5e4262148c2e105c63ffa138c01523a9033e0678bc884df009c8bf8fbf088a45c2013c30d004d087e30c821f261d08ee63f8c4b264e298a119cb132099087e97d924b0f1e050c3fc8c8319021044573420da6ba1a020eac8f903aa11347c64113822602620e6c64d06d1072e0e681ca83ab23e489641cd968e0e341ba8b4e83972a64a318a8a83631b9421641ab89fe14e20c4c363062d05b63718d630aa1009e013916d10e1059e1c38b2680532ec40148ba082670dec90640fd81fa28f2090c12112362f4a096c381082503f65198a4325d62852068c387076d03360688bcc8193084c367850f019103062eb854c80fb12bc263846680f710e42a640258b32180a011cbab127e3af4518400d801a008c5908b17004a2c9c1c680c1150901be1ba93a480530e3454e40238c6a00340378bd114662f34066800d00de008c5e98581001a28cc5e681fb17a21ba414f8b970756241c48180250efe189c0708bc90ae219d403b807b00fa21245e2852100520ee410687f50fe21fe432f865d0d4a012c2e187d90ece200c148933d0c261cda037c06f018200348f3878b10521cac0a2802502ce033c37880fd032e2abc55886a926210306006802506de1dfc0a285130c41008e0068023179a00340118a3317a20304066caa1179200345e9814303f614f414f800d172e0eac012821f103e1fd43fe81890fb21cec99e80cd07c636f45e340c1801a008c519834b06920ebc5e48bd3001a2f4410181fb004a0dbc3bf857100ee0302068d2f917ed033e553838d17d903068ac81cf01ee06b406880cf00e304b4099802c8047008c037c29f001a2fd45cd8a3d17d6030437581f90cea0eec3c587870fb220a43b3933d102e0f8c1488dbd17c9008e1a5816d069200941b7800d037a051428980231b7a213c20592130992132c0d58317057a06c49fa402382da0d2c037829f0e1601c41fb83e323ce1e3c3de81450a2606f4012800d0efe072c0d8802302ce07342898d1308b606642068a9b08de2a920e6c1bd028a06c48f387870ece07345ea92f11731008e1018849026e008c11d41cb828a144c0de834b004a0dbc006829f0c4e038422e8a0b04e606ac847816700fa072a0e6d1e70f161f640a2836f068a4f2456993f5267a148c55341cb9a261b0c38a91d6836311f42908be880df0514289802506de003403781ab840604dc0d8416d804a0dbc006877f00ee03040a285130c4201be037816681832fd451e80c117d501be8f3878b0e560514378871700de4c4a0b3ca43071a28520afc5e90b3e11543014121870e0e14558406f8286065c55340258c6a00340128a25164a2c5c0fc83b30f161f640378b2102420fdc6de8b1b237a213c58c412188160f8c99e8b1c80df01dc012800d162e289459286eb264e2c72012c63502be01bc012829f0c4e0384090415f8c6a0094037800d1f16447414f80e12242057c202911682bf112c01e858f07d61e7c38d80bb23ae024c865827322350486090870b0816484c092d1212096096478e41219e0a484c89091171e3a163c46740b38166412a037c63500de0094090840b2426508c205921306920d2c26584c92859048614f802500de1c2ca11807180e245641a582eb053e1c2c1a4932f017b0fd4009922c80e30a7c38583f122b2282c1a4800d0efe206c3db85e90b42180a037c63527b21014045808906960b4c1a483af07fe36f407980f5004a00343bf829f0c4e038403792a90656230c2ba8099095230fc14f92a90ad610141d7802503561b6c22d84c5285901bea25941125d240948348f5720be163c22583eb007a13643cf90610e3609cc8eb903480c707ac3634025801a00940318b11162e189c0708a25164a2c7437581f907661e2c41487d909e64c4499e928d264e04843318ec480c718d40128063039a009491b829f00e20094031806f02be) (ReplayFast.packedGroup 6 0x18dc3138063050e0c3c1638599107617cc78285a1018a180a163c6270c6a018c143830f00ca102c31b86330bee101c916830b002a00bc31083a707e216e416593690aea187c13a85870a620b1a30fc34d23ca227c11e861f098a0d8c18945758ba22e72203c6350c4e4da42ba42c7986a0b3c163827704fa02441e9879f0e3632f42038ffa8c4306440dc83128c3f30d416782c704ee17c413e86e10eb2487230bcb87145e2d645c48b4125c20342187d121222e163c187460593ba2e245af848b037917ee2be8b5f07062d122f9cb1916a20e2c5b645f1a27a426c12b8f208bdf40a42f745bb858e3e642dd8f8c8bdf450c894909d161e3e4a2f6c6e90e0116fe2df887e8bcb2f6c5ea848513c516ee0008f648b33229c7474589808e00b2187d1211e3a0c3c84a457d87220e2c59b45759e0a2e742e881ec84d709ac27f850f06c60ce2268c1ff03ea26d2170c4d105c115be28f8cae8ac7131c26283188ab344a481b90528a5f413c81990532046026c82844f78a4a13da296d12f1e3e096482644fb9e520b9c772430786224dfc18c404980920c1a0d5c1ab0131134669b8b2f13ad12f62f986a0816302c4235421f843e43ea254c0ad1529006e484905704f6006a24cc2d307450916122806283cb18640f2446b9dae3e6412c8f5488c341646e0912e888728f451b8a3e887b3a4c5e74411a76a4d3c14e40b5816a02c44df43c3887618021dec6a71d121d540588bc2871f189406fc0df05390e06149806286cb0a74031427784ee44ba1a2c0ab059619fa186c063054e034c14e4081806e0202171c03700823b92167d0d91e22095c84442c79f323b5c12b8f6485470c3491d42a182721f4a11dd1431e460964829422b852e17ba10fd14505ba414a10ec52f209507560ea88f9225107767798f1d04fe3b5a00cd3d9003104460e58ad1043a17244778c39070231ca00cc01900cb0ec4031c6210541006600c83ff03ba0034150822b17760d2c1a4861d260609c4229859d0c6e18d40dc821f1db6018c33e832b00ca01dc20284c504de06d408882ce843f187400684530bee0e9c28782470b7d077600c88e703b908760e58ad10b922b4a0eec01917760d2c1a482a70116022407a80f30b3a0a8c1dc829d065616ea0e1c2e11159006600c834a83130b8ca014155877a418a00cc46b0c6a0062088c8a7043d019615e887f0d9e143c13593cb08a10126024848b08fa27d2024cb9113ed009e2ba8a56803300641ff846b054218cc2608189004e01242cf808d08c2019c9db829c804f006413883ff08d606249818edb0692009c08d924100ca04dc26384b50d9e14241378077059e0d9410f841127f604441838c4b10162942088c34507122baa013c3ff003209c4235818926063b6c319862706920b4c0ee81550ade126411d8111004e12a425e859104aa16bc402402786de01dc0138833095e061410e8d3716b22dec0e18a2e843b15bc24c82c7043a0f5c225843d0f3e3d342218fb882230dbc2b782d30be2044211dc56f05a60c5c15e84ef053a076c0e993fd0bca4ba4563816910de13ea0aac01908d60ffc0c4930303ba0d24169827100ee0b3c1c7836f043e1b7c0aa823b030a3f7c431863e871f0c5c15e84ef114e05544f841dd84e23b6c31b8633069201dc1958299065250b4152836f114207743f981a909ae126c11d826f804e09bc2c4852c8477055411d91d1189e311c57a8a508477322c9fd823a82ab0c1c0aa93fb04760e3c3808a5d038631d21c7c9b9038627f20c4c6370c660d2413884530bf217dc1c9850f09fe4c0c1e18189071e019c14c83290646091ca16808d0afa158c0d4804908b50e3e14e85bf071d11ae00c82a6858b1344839420786da0b1410343659906297c62386e50e2d0066045808906ca11ac1a5800d05460a1c00c82fd0ed61802268d17905ba442a235c08b011204ac07a83650d0a4ff21b2c08b01ea03cc0068365054611ac3698099050e00644608269073d11ae00682a30116022407a80f306920d2c174828700320e7c15a836d01321b44194829c86cb0ffc006836505464c0c1e6812b0116022407a80f300ee101420483490696166430b8317005a046c26380a1014a09a404c86db0bda11ac5d9944b0c5911ae006807715c22b3c9f78dff037a28a4528863914650d962a88a1f081210140458089025603cc07a834b0c2e00b404782d30692003407083ff00ee10ec691846b08b6028c2158099064a0ca418b8365023612d426885fb20be41ac820905d20d2418c81290651eae018410781070b1a0972268ca1f15a22b3c30f84d101de5182268c1450e2e2872235c12b0c2e00b4691843b05a6144c2638457062e50b437982bd09a2181c23585fb0ab2418a2fdc6050bf640dc27d81688ab3417c81a905d204a2294830446b95a22b3c2ac814508d519367a48441200918fe7ee901904aa3f4a2f6c5ed189a4fbc3778c8e8c4300341514617817e043c18b46059b8217ea2f2c60503960b1e16385e50add18168a6914f08823e722fdd41121ba0c7c7ce45f1a5d20b1c2f2c5e51fbd17b6626871711111346192810f064e026401681eb09a202aa2f2cee904aa11048b745bb865202642dd942d0b3a177637986aa8b770a1c00c82b48b57386423b45a5a8ba4fca2ccc325021e22c404c4589889e3eda2bec00d0542)) (q (ReplayFast.packedGroup 6 0x18c15286d50d1a1a8412d834d01ca2e7406f85d10cc20a5405680eb0c7d039650f81ab02ba198414087610eca1d8c3ec87f90f1a0a3444e828f242e03940568b0c82bb287c06681df0bbe051403f815d0e561fd4072818318e506ae50f80fd035606b403f840f11ae3cb478b8a6b0e6106b631c89e883570334067814517a627842b88bd0817b0d241d7840b035602f42638317064e0af42998637054a480c34340bd8b42481430181ad0bd2125c05e41ab86920ebc1ce92b9064e0c949c6840b040a018c15291fd03550e769cf938d245a16840098d470c0617a42f3840b095e0fd41ce8538872b0e5490b46478fa214e205ed38d017907b60f6839e8c3f332c50c430b8c3e0c2a31fc63f15ba4b1c584463f908a1f2231cd217258e27da286c5d50a1918be8909117223a3e2c84a85af0b3518b6632851b18951886426851518cd187e3f187af0a2a30820f2c1e51681148e15d852315310e861d0807915d62c2428d8afc8ae301fc2b8451d8a3a283430f8a008a3b1474428461f8a36284a2a5c7e50d41148e2918b888a3b148428a8a0e82330a7408c83e8876f0fc422c43b5a01a3f3c7f28ee71e9216442a5410d843a04348c343a1876e14721bdc3a107690de61bc837a8beb085436e43c588a60034476413f878a04fa1d6c3ad0db1061e10985f48007000c0c341a185be0682305c3c10e6d182610b864e8ae307ec2b840078b3a001a2b7c6090c161d0a27fcbf717de147c55543f38c4a06de0db856286a713fc5838b0d0a2e2c020dbc3f30add03961a99458812f025c07281b6833316dc0cc81971e8d185e2b183f48c2b50ec77a45fba29e40dc83141b38d0a06ca2f8cfa51e5e454485483bd22c50e462f8845a8707005453c422b845602aa1bcc38306f20e4461d45f3826a04bc01645f1a44e02941399333113e00b41f9930289ff13fc2928519196916de7f8911f032a3e2a2d5c1d927f90b1e163941889a32a845558aad0d2e2702057c0af163112762d5838e86a707ec26842e585ca16dc24e41c586a62ffc0e28ba08bdf3e345638f54813f062404f8768812f025c0db45bb975606f45d045b784fe09e47bc42e59eba40e413e90628523145453d421d843a0a4482d82e51f9916ce82592e9222d166680b84411ea1161e03691288593043c16443778b920dda28ed3e70a3915f68fe923b0539029e0b980a6881f103c7d440dd88ee1c2c06e44e38cda1d5a1b1c675028619e4271422586c6089483b858d20e915be06c8478828319dc0a092868acb0eb41644563805a036442c454b81d606ea28ecc8d0a3a32c2293c07f14a914361f8840a89ff15bc65d44bd971e2e1c2928a9689531b9c31744758aca102a210c57727ba1082239c31728620a8206ec47508e603742db41ad83b6074c0d644699506149451044398a4e10e206cc0d90e91101e23c80d90ed10e1e539831686ef1b9c409888c849b465c12684fe86c708942ca859122f50d167678ef0866f419c6e09150861f2e241bb8b5886171ebc61242d79e02421c12b9030831317a4234415582aa062483f82e51fa50b3e7ce8fa308923e92163c50d177e2b5a147c619242e27e2066c28f01990a567988f07161e3caa0f6c539095e07b2147c28f18da0e5456e428f87160e245844277a7f60a3a135c27d23ad099e1cf82f310d9027604e82d683db21b413981be83bf07b40ef8a1883db0e2435741e596b20e1c5c441678bf62c440b38b1683bf0e2c51141dd86c612f205ac0b5151a02b44e9418383fe07220bac9d7137e277409689ce81bf27444eb8c3713b9036e3588f5e818b0ce419b850f03c217a40ef407b83c2077a000c6350c4e0314000843b0686075416185e90d8e180c2c585a11e0a08cc3a0807b23121fbc16984c72686036c70c85330745036e69788e10a8e035e2258f4680f71d343a3879d0df217342d79097213a0fac7b240018c6a000491b8f050c4e17bc062836f00ca102c00680630c2e0e6c1d1807b10ae2ce45b68b6b16a2152c068407b82ea18dc319800d08a617dc2fc853708b601ec14e81d30c5206ba03dc175052a09a4135835d05960d1403d878107e6069c0f4409f813e0262000c6270c6a17bc062840b0c6e18cc0068453000248b42d082f10026005400b8063050e16ec0ee80db030618cc31b863508160194062806303ba17dc1b7800d08a608141cf8b9d01ae037c436823d0a26079425489d683bb4edc450875b0539036e31a82770c4e17bc03182870b76031400084ed165a0fac3ca91a3245a005c00a801305e216840328633001a114c06d8183872e060c14e81db03a6185206dc5f7050e18dc319800d08a608141cf834d01ae037c43682cf113e024413385e10be1035e369829504d616ca000c6270c6a17bc062836f001a3c1403182870b7600044e980eb0dbd000631a80c51e0a018c2058633001a114c000839703060a740ed81d301ae036c30a4183a44e1c1a000c063050e0b4c032800d0c4e08141cf8b9d03ba060c4708001206e408a0eec5f90bee18dc319800d08a61b4c14a826b06ba011c1a282a503d2191c0cf40c58c6a031421d834303aa17a436381dd246e3c14006862700c62ee430282870afa0c3a0eec6030b42158a062c635018a189c91b81ed1e0a17bc03286370c660034435806317720a1c2be81dd0b7603ac4ee40c58c6a) (ReplayFast.packedGroup 6 0x3a6c4058783023e1fc42d6858d0c7601642e4803302021ee43f083250e121c8440e8083238e5094292813f1a92182c3d587a700221bf40b1873508324a0209fc49b0a7a23dc3068de9269210345cf81bf1752105c20a813e864b040401985ad0dee1f2c2b787431a921cd420a80cb08d9035624784890906277c5d18ba501aa172458840d581aa19d40fd86e923760f94344807707c620b4643940f0ff207a44488ba882072eac5d38a31127e00344ef810317410c8613d90d883d328541908aad15562ac437181fb15420eec3c787f90ee22a8c19281e903790c9619084d083d30c845568aab03d2120c552832501aa465498c4329837a2a820f4ca15155e2aac0f48aad0c360cec55241e983d227042478329067d07a60fd800d155a2abc54285c9154e07a4a20878283d32a9c2a086070c3618945568a9b07562aac376835703d2123c55189c101aa28545578a850cea172494687e907ca20b441383e30fba1ffca07932309d22aa21abcaad155e19d450a91f90fea2a1441485c911190cfe55286251536186c55686e703fe1eec3188a84865307fc19f91c50652285219fc71d0fee1eea19dc00d13821ba4380832980fe2a12192caab06422ab4376848f1382106c50a83e3154e07ec2a787f50fb24cf45574321942a2aac542800d13822a9c0a194751541040e08191e683d312242458aad001a27020acc1590dda4b7a0accb850dce2e1a015c1fb00560562023c0bf008e07a2115d2f504550c168968dc120ad0c0e01e86c8822f045c68d8d8f27d2379a17ed02320b6413c826926f0b26384217bcb7b152214945be42ef80764622042c03501090b3e16f8e2e859b194490982cb801a005a125c32b0495039e49c861504fe039a0c8c297032108be5688acf01de08ba163c22505820b1c81b902500ae3bd2163c2c11d4640dc77a42c1a0ba4294a0f8f2a845f08bc1608acd06e62b62160c37d071230ca0eec00d088506460c881dd01550aee9c08bd2852b31842418c5285030a04635428f842601cc016428d966e18645a0428198b6120c637422f978e2a941ba8bbc844f0a6c3fd4029824200a20becd51056100a6117802882f30e641ad817902fa0d5c45592ce840b019404c41ed850e018a0f0d333244e09d434d850883bf06f409d41d781ee034c03141ad8b3e4ed2089cbdd05ee044c5f941ab856a02620d2d31909fd068e1ed855083071cac3ec92a519aa4cf206fc2f901bd059617c816503ee27da0c0cc6918d617245ac41758a3e14945bf4171a3ca0c9c649416585f2037c52b415d963e2c8428b8b26829f2f7c4f18bd70a4e2c620a3c47700c504ee43993ea825b112c224890881fb2134290862081cb4b1465740df83fe1e1206dc5a3086d03662b282cc819f273459d8485168102f65d081451755027e4f5814513dd011e0d1813a802f0a9c319801700ca18dc4358019008d025608380b6808f005c31b806505de0c1418181b90c6a114c20584c50966011c1d385bd0596018c1a4932f0daa0534027839080fb0f1c77d404780ca06e42ce938d0c0617d439f87a30546018c24e857c802f006431a834b002e04dc00b80470692102c229807d0bee17e42879407075e340c41a870b0b7a18741d386370f0101f60238017280e0e5c20584d7271a0d24681807d106a1b5c03191fd053a489c2778497096d01f61d7840b06561c2c23a861d0c6e075a03ccfc31dbe09647af4017808e0d24169840b08a6005c1b793db05fa0e7c26b80790bee17e4287807d106a05340a78a4708b6013c0168563085610841fa407da7b60d241d7840b08a61c2c03985bd23fa1fcc02782b480f308141a483af0816114c9c6807d009e01e45ce88d9101e02d415d80da80f34e3477880630c660e848fe829d253206040528146802f011c1a4840b08a6005c11382ed096a04e409880790bee17e42878659036e48ec19f81e107220d9203cc2050692114c04a807928462e7446c80b5059d01e606685750d863bc41638c9300f102561d7840b06521c2c91d847508e610bc04f4017808e0d24169840b07c6135c24d8017087617dc2fc80cf012a0bac15e86570a1a02f4a118b9d02ea17ec06c8b5916f62a545178b8916e62d340a1816506e103662428a8f169604b45bc40bd839621bc05e409588a617e42fb850f09ae08141d7833f03c2053c22d8a470c6e0a941f08094819f114c1a480170bf217dc287804709ae08141d7840b0e1616f430e91fd0c6e0c8205ec0cd01fa033c0a1833b09be01fc3ef89e1138233ec4f44017808e135c1028349075e102c9c68017062e0e1c193832500c618dc31991fd0a0a026200bd39f271a48b42d08013002e351c30183f5095a17a42f38c1880fb08141a483af08160ca4385847523fa104c04f4047869202f49ed82fd05d219ec02780df034a0e5c1d7840b008e114c29b853300fa4e349cf802d07ea036421880990d420cb415240df873e4f6c027867b06920ebc205845301be17dc2fc84570a1e0a8c41a807b06ba0a9206fc39f075e4e340f685391066191c8fe8181014a05c42c440bd817a14dc1a480bd01be114c2fc85f70a1e0ebc2638531062e0b0415e857e81bf0d2405e85f905a60bac902922d005e004c10c84530bf217dc28784570876144c1d7831b08160f8c31384af0a62287c151833f027a078424b83f50aee)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc16982db0636446c0238ff68133414c826803d0145023e2f58215014a09cc91384a5005a4c0c22b8115277d000e030820b27b201ec204800d01c2023c1b780990122045c08f809b029a02ec12a8d8d20a217a46f2905b0b1a1acc46f825d0006041c7e684b520a902ee9ec807b0812038482c80bb080a44ba0a6c11701320384204807b27b2047c04d814d20b244f413d81bb1632115411c414d822e0264070840900f64f6408f809b012216c410583c107c60034a0b90510bd2379482d858d0c7a154422a81b3021e00f41f582fd0f2a097c3a1411fa286414ca2d9416822f00341e14099811e0f8c006809907864f64819840921b20954869806500f603d407980890116101481980e111c206ac81b831b05a60b6c0238fe281334f64819840921b209542c890d307c6061c17781170e8a2c649a286f7219a1c3422a811e811f0f8c9ec80f501e60224045840901c204ac04c90d32066379c86c90cb04fe061c16a8255022e0924237808f032600b405f8fe281330f8c9ec807b0812038404c81e7223a448482580b30b22061c08b81ba813302449ec807b0812038413e834f0132516c20288df089600f428181118aae099204cc27d013a01ec006809906ce2c52087c50311be06ca04ec3ff0139028e82c904f204641442c783ca813b1014051808b042e022407980f500ca043c01680a5013a00340a883330aa2116c29880630de60642085c59f07b64ed2051c07b0112022c0a6840508120aa49ec8111042e03d407980e10216043c016817903ba237c07980f527b21024154811101c2042c0878217005a05e40ee808f017614bc82c904f2046028c2c785ad00c20fac3ca919d03c60c6c0f68242817700f46d8879f0e361b0405d423384aa42220eec217021e00b420480e1036606ac18d81e30922028c16488b30a5d06ce897904d282e43320d5c1ab20b2413c811858f04824e841f541ab847236c40dd8795211225c486741798d7e3d547c78f731eca3e3404d8db11f221e540518178829b102403d93d9042e03d407980890116003421d814d0d7e3d547c78d1b1eca043c016840506863e342f480a30c463e6c1a88179a33a090418d81e2829b10ec204807b05524f6408880f3001a112c0a688e10b3e1044031414d881201ec15493d9022205342258179080a425c826818780760954283414d881205320bcc409022e053620282c2822f4f640bc844b00f6048412a81168243101484b41178896045c9ec81210f561d3c0a685c505de05e62028232829b00345914121801a1cbc23f8b22822f10148924111a0a64274a2d91311f26450c869859100760184048827b23121d4c3a2874705161bdc8ce86f923be09041e48e6518461ddc254410b99e2045a04cc6d1061901ee00683cd00f5008e49f8bab00462e9a03dc09900f602240458405001a03d40318247050e4f649a6821301e6102407086010876042c08881b3030e115c0534111824200a40888491057d0446437811108c1042e0f38f8b21961c4c88b407b80f60266044800d2512093a03dc36f269a084c07a80f30112022c03b800d01c20c6c03183cd048e01ec8e18179027a07642bc832f029a0e8c0478185073621f4445886d095a0f74232860108764a7c04c8d2f11c20abc7aa8f7f05ba0bea04cc099043e16ea04cc00d03ba183c21e407b85a600341e6806306de022407a942b269a084c079808b00ee4f640d582b50c020264085843b07b604f42bc807b062a129c22b8137060a2874307813b19710c1686b830520ae09ec7cb417981321a140bc42fb808636c43ca879f0eda1c6c05c853a85f300342a1424b801a092c30c8a2f17121a441b0424ba49e2d6a077cb5b16b22d4c0fd80ee83574d3410980f501e600346f292890bd248cc03d81aa82a3054404e40e38d9e1b34071824a84c7101c9e641bf8a4a0e520a5c2d302a5047e00c90d0820734447328d4926ca121c9b9400f8206412408f9093222606fc88a859104aa003c17c8f1b006a015c7c480eb257616143848627233a1c7c353400f85f206fc88a911304c6443c08f909300c203842d78103209209542c88f1b006a020c2c28ccd0e121c44315919d101a4bdc688814b001d098e13182fb2219098e08f90930206412488982f904c63c6a17dc4cb07f6040c8248fef007e038408f9093037e44542d782551e36015c11fc0830e1246740f6823e856f112c07588a884c7098c15b88a8837f047c84984091e36015c081904904a6444c0df910d0b2e098c75182b781d63e220dfc4cb037d098e889844b1f1106fe0df82b71e36098c1fc910c856f10040df4263823e424c081904904a62b1c16982b6837f443c0df8403221906fe08190491fde047c84990ff037e094c00c8f1a837f00fc2cb83d70f2a46740f6926e823f047c0c79114823f3e24081904905f23c6c12c859100c60a4c8648287037e09ec17787450e9a1d1c8d187190df2098c2ae85cd0c4e047a17cc01921fd09862c8825904c2199208fc103209200ec300843b023e475a15bc34b21fd06fe049809122220adc8644103a1fe040c88a813f02c700343da413fa426005a08fc0eb2225040e91b82fb220a006478d8f89242644342c782cd219209f40488433222503562a9893e80670be41dd4023946207ec37488fb11ee19d40a18103175a03548fc80231e16) (ReplayFast.packedGroup 6 0x5447698f091e1e108c0a9c7970f82124c38b813a82a3117421d8215033a0544813825902ba174415083a32149054608d825b042a34ec3cb87c1092604ec98c815125160a8401441518276096427b85d109e5015e02b8f71218240bc85a90bd084618ec10483bf0f2a1e7c3cb856f0e9e1f0435a8493281a04ea02bc20b00ae3cdc77f8f431e7e3b841df8db10c761e543cf856f0e9e1ad4798940d09e204ec6568f051529015e02b907504a605742e8915309e244ba02bc05704160efc01b83d911523a8c3ca879705ae42043e0863b092615bc93f813a829b0044300843b104a167c2f58ac30ca2018c149828701ee03840a681511f86420c8bb90bf056e3d020a8cef102aa05447b790b3205a054c08541559de23cd477e934502a740dc2e884990be1054602b8e890d4e338c7d7414da17246148b88e891e75039606685d106520e34593407d896a078411e401191ce03dc03182930ca21804412859f052e1adc0018513143e10ec2f58ac301c2131c008839f045e508c1258155058d004626386010a6212bc47380f700c60a4c32888250b3e0a5c35b800322b2073c289858b0bd62b0c1d8826900fa00441a4833d069501f6379840b07c6287c1b783a30ac20ba411582d30cde053477c807d050205140728cba80fb4fbc0a8807d02a60ddc2e4860d241e314a0a9cc61028a32920a8c2f9028a483c2e48a7c80fb4cf453583e506c61f7c12c807d04ae1de47e48f150c763964810414d80ba0ecc0a2878b170e28bc0c18b7a827f0c64099c317057a0d2208ec1990b6e3e5c0c98ffa81ef047410180d3000603da08ec601104a14dc139859f08b504567b0903d04fa5142088c32120b1043e90983148217163c08e40859ea23ffc042923727b23bb480d80eb021e042c808803705d646bc166800f1fd20d3c048827d02220e12087c0850b42042c808810f087611142ff85e9202d021608a8fd71dda20fc80e80851ea1042e201810a823f47bc35c410b8266043c08586b3202d042e80e92131fae042c332874d0e323d44206811f2035042e80e92131fae042c7a8827b07023fa2090c093006203ac02d9208810b1644085810f0242404c042827b079a3fa208ecea300120e12087c1151dda00340878635203a09647eb813f1ffd043e7a8811d1fae18d480e8627203605347f085af0b36043a0a6c1151dda406c0758635203a04747eb800d0c4e0e044e59213246e3fa4808840b05a609f42c783eb0b36112c7519197201e1e542af800b06364e8c3c9411d8c6a407408a8eed0c4e042c80d80eb116a0474809408584b2016401a80852312476c3e2826103ee1d14373937d28f5048680d811d831e4074090811d04b204ce08a8eec824309ec0348fe8823b1644177874d0e321e741f59011023e115408e411fa02e166408a854501d63bb208ec59f042622842f486b30c6e093208ac115080a404208ac003079e005c7ff410fa4264042085c03520363f8412b85af00ae3d44075823e8107015c12c8591006a1d548ce870f0f3a201c04183d5091a0f9a083c58d0b9a399414f404b81d6012a07acaf7210503ce3478517242d03be0da81e880b746a437b805908be016c1f640d58bf208d41d340c591022c1205dd23b0671028e41585210521027615380630c3a0a7204dc379013630245d883731801026e099837f07162ffa047c5e5011e279c23e89e4811f12042458be48117022c5c4851b16cd022e28a8842811302247799059209a1df4811408984722f8478f8847212d01ee8c28f3b20f6054c8b8405fa0e645d444d917880bb00340778a2880230c640084047838a079c0114011a46e3c1410e8b3d144e2d045a180d5166d000e00c8405000600441ff91308023000c204801107fe44d201dc03b04f6475a008c00300220ffc7c7401180060044225805c8023000c9ec801107fe413a008c003013a00441ff90f68023004412a800300ba40dc16e804707fe44da02ec3ff2249011e1698021801a1192008c00300f60ffc84c400380f64f640019023081242842c8909d1b7e3d9426783e3013a03d40798089011603840088021008e023c84d84410126117c04d90971b620c043ca87970dee46a43e08809083a1254249805d00be18ac9d8409b801a042a023d091213a408c8508f6507c600340709089012209ec023859f0d6603149f8909b0882117c1248bb705561d72023d023211209ec04890a10b22043c2259096802301ec001909d27b2408c20490a11eca03840089089282e112c090401180f6000c9ec9023013a424484e84cf07c603d4079808901160034047909b11ce428c16e876f0241000e04e93d900063d547bf8011001a0b6c16e8f471f36379426984d50bd21aea008c00308124f6403d86bf080a17ba001c3e327b2027407a80f30112022c2048077000643f481f8255002243ec700800d01c21acc04790f52186112ca0b401184aa00ec87d806104160f041f180e121f24fc4220809309b21c3422f862b0f561e94516871b0e9e00443e187b101721fbc08e8493083a14640ad400387c64f6404e807b01ea03cc044808b081200340018065011e042c1f1800d06860264023945b0ab2239c10f40478076018410583c1008e36c489788df224e024c38687ab0e0a1d3c1568010808f00ec3ca879f0dee46743a7870d227a09542f187ef0482)) (q (ReplayFast.packedGroup 6 0x94205800100e64e7c02e923b01b610bc2e9405d82be17a400d86c709ad006e006815f002e17a4012840b00024e3430185a10d8e12d4041805d01a6069c08d807306de114c1fa8471024e081428585f3026e04d409e832f26660294103868d00360c2c02f812d01a203f2096cbf7191a515c09688e081a347442a483470145017e02f86e501a20d1c0518a7e80bf03f4316401b81a621ec00d807b00be4b1c602401b80360b145f0905680bf24fc526802b18490176041815f002e17a430185a10b160094363836f07460e7c02e82d305e64ccc70c836d0d1a0e8443d818900be2b1c77e9085210604ec8224189a58e485c56e89f7179a31ac13b8c64810717a48c68189112e020a04cc405013106ce0d981c10ce506ce0dc81b3096613e20d9c1b9098a071425187cf0fd60f3c2b9853f0a7a06cca3f8582838b06e42648670838313340dcc1b9038213d42b985110ce2164c25d41b9838213d42b985110372130c2c141b98a7e14f422381b90f31070627a85730382057c33841c1838a173c0e0858303961e6c41c8581003218420e5c6fd094212bc27c41c18a7e14f4211844f03821e6c35487ed0c8214ac0c281950ce613c42c041c58bd22b0a0e0c53f0a7a108c227852883731ecc37e87ed094214ac27c8195097e19ca0d9c5730b06113c33841ad866a0cb400040938406075a02dc0930882016a04cc09911bd06ae101800303ad03ce7fa8ff901e63fda0d4d05120aa139c82b400f907a06a404282db001d06a616e87a8833b3f8c059c27b1e8d02b65ae81bd170d026600193d900320ffca2d8099015a1e5437b90a1226a1cbc386845d227a09c476d40ad80324f6435f81990dc10266031819927b2006435f803d0b1e0f643ca91a907fe0f3c98182711db6026412a90992136117c6e989fb17aa4224056827f043613bc57280b3072e302a0ccc01927b2101446f945b08961afa032c065044d064e0328534832301940d4418780ca21aa093c065024d060603282a482ff01940f5417980ca06e205fc065017d02ae03280aa82eb0a6ca194171938a2bbc57285ed15d50596001924082bb0194400406f90de07a403782ba82271b3c3ed40a1884e138a025c317009a0c4a01dc04b1dce3fc4202803a80973d240258fcf009a3fc2025c16502ba403412c821900ee401c02581710769012e050808502ba059401881750876044c0d682730c4e0a4c02541758142021480380eb02ba40340b2825902ea4014079900300ae0574018862700d2012a0bac01108aa274a050d00701d6057480681650b3e09642c88219006201dc0b883b50142400c76280f30c4e1acc802417182be044a050c15d201a02847ed85850c4e2092050c5eb02564ecc2de8837014215343f281cc82cb057480682590b22086403b9001200e03ac15b844b1d463f6c1da805900d2400a0aec4031fe200ee0ae803b009a3f3a01dd001002e00447f280e11b621e7c38d803b1e910576800900708963d2202ec05d2802187a0adc58f07d5055611b8fd882a71db4167415184ae2be20a6c63d241504fe9818062811b000c046413b8c7a03da026c5a1245a01341668065002e00341dc830d06920cac2ee41338bd217f2025cf49201a401c0258fda824318f42c780f68227193480340f78cd2208c41c40f380b20482072c003190d037e089800d011d01ae03588fe81a7037c0b24011801a0042066c345284502d62648466815f084c126408384ce0e8a013c2f9004d01d605a81e9015e272a02ec1ef03e207cc4db405780220a9a016cfa31f4e3d9c7ce8ed91eae020c35340118006004407b80630c0217ac56186510526239c12d8057005a3bc403a80cd00ba1d7c5bd40cd86de00a409f81ca80bb287c066805d16be2d64079929d16ad033630c86ef251e2e2454a8a2f0f164b1466392c702861f645bf8b4d0d7a26ea03acb23171a42ea016c057002203dc0318a1f104a167c30085eb15861944149829701a60854066944d04d2039494e93330936013c8ac802d1e0a1bcc1a491e5081605c433783e306de01d417c828127de04cc1f285c9030231c42928ade82670a5462f407587661e2c3c787d90ff2137403a81c1194e120c64b4075995632941d48afa805b126c50f805d203e0bdc25585d1005a01d41f18159097a46449cd8c4281cb018c412859f00221804a26826900ae03dc50f829701a6239c50e80e502ba135c2e8849b05ee050c11e847907c6137c3ef81590f22464421640e581ee018c412859f00221804a26826900ae17ac561865105260a5c06983b111ce3c1422d8a7108f20f8c072836f026600a2072ca1d018a287ca1186f306a608ac9f785c907ca19bc907813b18bd03362f58ac30ca2018c14980f7019a3be40a840cd80c617ac561865105263be400880f700c6287c412859f0c020334277929b00ba03948e88b8525222dca066c2692899015e00886010bd62b0c3288063052603dc0a68057019a12d40bf81e0819b054478284f12846077c066415182ba174445784f702ea2a5202bc4b522b2004430088250b3e116c031944d04d2053407b8a1f0876162c2f58ac30ca20a4c14388e701c208540f08a71018a287422e80570c5605440a982571d1205742e8819d05420e8c1a5911682a7046c0a98ef704aa05742e88f2b09e23c7a0a9c15307a1054622e811b0876) (ReplayFast.packedGroup 6 0x4b417a82d3014a3d648398fd12086065407f81290e421db43e584b320e2191415882b909ca0d3435040a58b1e3d54052801280bf1314033808d002a4ecc0ba8165010e10242ce84c91ec203d4841907520fa3f54227805f0bd217f401d812d05ea0b4c212904680bf167422d80dd00be180c0da856d01be0bfc088403b800605942648017036a023c01d811d00bd00ee0ba84c90b3a116c01d85e90275023e264859d08764eb4137403b82ca1324001801704e24ecc21d82d302461324056803b1f16079c04740ad836a02b408e81e8815b0b4c04b8f770966004c0cb88610202415413f8f94811f023c19b40a382f21cfa027cb87009e2e3c0518b8b001a276c056848516ee122c5b58b5d04022c94986878f06f61fe45c085170391028e31382a7015a00345c5848301ca2dda027ca9716ba2e3c5c384bd2579002e300800794c629440a28513110e4c3c051817723de001c5318a51037a051428991e70f1e1fe400689b90de2066c9878a6901664bac3c588290fb21e1c1d28a6714be2cfc33a94050d4602f40278a450b5204dc33a84d70596126c0058c4309c200140a493970e41001e9c680068167017405d92130c0218dc31a859f276e180c2f3817f080a0334059832b069103361b7806310ce009477c40c193a62d9c5b6805516ca07fc347816c817718042cf8603242618d420284b1098608ec8a087a310862d9a059c2e51df22c6201bc5d5018100c601b87411dee00c47ac40a984f608cc3f740a5a07e08b482b409fa8a2045413c827f1ef9023e08d8513032a03ba045d3030725021e0019238810b18dc3198635276616fc13a40838106132c00b40838006004400691590aa2068c3da85db0816075c03181d306920d2c176813102724b3c1f9923a8103020c37a407180e206ba02ec60109860fdc1ee805d23ba33e430d81db04c60034229938d023d017625884c307ba01743d1860280bb132425884cb0986180420284030f420f741ef8063001a4e34450939f0c3a037c170921300ba0604040867f02320c9c78240818c6e0604068867f0662043c058405d836a0e8404b405b9f2e3e547cd803f1ea9015e2ec80cc80ab022c5b280db1705014e1708cf9087100f630092890512118a009cff900173d1c01e80131ffa002c2018ff28027014c0058ff301d600c42cf921300263f347fb8259116a23442f483c51fea3f648cb850f0151014e0058ff30c4e004c3598ff68027002c7f992131f9a0964206844107ee03ca005c00b0c4e015402b8ff70026014a02bc5a10265004e7a38091079e015c7f8883f1ffa023c772858f00aa035c05d8085246e0bc47f5863d041e48b400983d50f2a46a41df85e100b6107c3a18ff508ba169c1fa4057907e3ff42c7808f1dca035c1ea879f0e360b8c075805704ae3f641c0826b1fc5015e2c7810b245209f47ec83811fc501567e68f47011e3b9441f8ffd04b2002c313844b00560adc81b8fe31fb24ecc05288e700ba3fda029c0571fc5002e0058f46807b023c772402b8122165c13d84328017002c41f8ffc8017023c0ad879f0e361c443ca876d0b1e112c01e8d5d1dca02cc075802b1fb2232412c8fcd07023f8c04891d7060248dc13e81f505a646bc7f882f11fd618f402981210dc606fc9a9864300160202029c58f0a4a03da015c58f01d623240ad87970df21e7c388844b0aaa4aec043800900a6015401581fb0602063404f40b39dca0b8c0a8408f811e1024059408f9ff24f647e683811fc63d1c13d808f031e3ff42c884051fe6035c6e081050439023e0318175027a18dc1c08fe327b23f3414c8f4704f6023c21d818707b60b4c6e08ff2811f16749d6827b1ff2003424b808e827b000c153413b8bfa04b631b818681674f640aa80b31ff1041613d80911b820c0c1698308816704147f184051fe64f647e680d701664d12082c3811fb24f642028ff31f9a3fe406b8db1268a1e5437b919d07fe3fd4386926f1fee0a1c139819c801f0d5400740bb9fe613b47e680bb0296119205dc6330c6e052c0c3405d843202ec02e80eb1e8d017610c80bb04b202142ca821d001e0b4c02e8f470376228c7f1405d88823d1a021c05d0d2500de01e803700863b42076c63d05be506a05dc4fb1de502a622a859f0d6622840c0407f87ea16e405d406580260074122820c80bf07a450d8aef15ce04b400689c5151a01fc0fb92a50e521f5c991872b0fea1cb438e8a6b07c6050c33a88bd117e2bac0b8945923ba0b640618ab301da0eac054805f0dd24fe4082935f09d618ec3e385c30b8e1f5437e816f0ad22bc43098064825b2bbc546836915da2b9c33a888d105e1e4456b816b1435049ea2a914a81fb424412a90fc81f716c483740db8a422dfa068c637001a114c0318349004a091c2f3854a817b4fec34440b1801a114c1cd81131af500fe01f85470e9a1c943a287cb05ce306c8e0851f238d02267828088813f06cc5d74083836603ea032c1b32691017e0d9873280bb06cc381404f83661ffa012c0650691006e00d85e9001a00941388434804b006c1ff813e803700340af80170bd2180c2d08025271a4e7c363840b0036013c0c084fd24060d64289836f0a72131c1cb800f013e02f413680b10519013e000923b0cfe11c40d681910746131c24f401b8bd2003430185a102be006c0278453002e))) (q (q (ReplayFast.packedGroup 6 0x58c1ed840b0af6080c0e7843b0012004400685db003e0e7c1d180b50042089401186d10d3e00e426381310272116c30b81b7003a227a011c3a305a60e7c00686f3119a0eb4011829b04a1008e0708f05004616944708051272640dc7794021802200342d082211131007e00685db0512000c2a8816307b6102c2bd820303a6073c004801100c6007c23a829b2476115c01b81610b42008421f8b9c804321ec06281a506a6172404f401f801a0a24008838f08a20a741fa85fd0dae1b4400f80650b3a16841b582d10041008e07080888043461c1838046801306ac0068601000600840268163002203841ed840b0012131c22b82a322b2073c01d834b0692018c19e82d3050e01bca11802d005d00260b18003001a18041ed840b08760a24010804d0022038404184d722b2073c22d80090046176402b856703d1008e1a4831b06960b4c018822506de1f441cf82e9007612b41a680f9004600ac01e8041034a03141a9827b0b92439a020d17704b23cd2015c3d70f2a1db4159804100f64114863802b1e3101060628353016e17247f6402380f203141a985c900463ec2004c063050e0d2418d834b05a6287c018822502b215d45ce802d0fa20e7c17484ad069a03e40048041158e3d7c142842c80833d647d98ded1f0500261698031001200f4111831f0e8a431487481531fcd00f6169919f20ee410c8398195029900260188ac707ae3b8c3ca879f27261db438d8009056602e482281951f9500b611285d9058200b404f80e7077a05a201dc21106910086006803b0256008494480b50c0100ee00682ff08c9008e7b08231079e17a47cc8017001a465c1918f871bca3f1c01180831e9d00de0508458804f0014205400f807a14845bd803d0a42045c4eb85130a462d6421d8055054e010c013845303fa00dc01d80c7001e2dca01dc9d725862c8201bc04f02ee24645ac85c1006e17542eb869b023e12e48d88b7b260a19d4187920e804f144c2918117007a148421d8055054e2d644eb81fd02ee114c1708b7b001e17542eb811e801f28bc5ac86e502ee0104013803b07ba074c007811e808301045ac4027809e2d64517802703061e2a021c117007a14845ac89d703fa2d0402186bd038e013a021c03d0a4207945a0811716b2275c0fe8501036101061c58b20807b045c302403b82ee013c013878b0f121f64410803b26661a44356850114ee2d0201dc49b26462dea017c1e9005e2c9a019c3ff000100be59081f50a2607243fe87911b9e2c5a014c6cb0225003e2b5800e804f07e49fb4023834203b2007c577076d001e23d83f2800b4f6400c83ff080a000c204813d00c618cc16c8005008a059413884c107d2131c003807d0131001e09e800502ca18cc0318045000613041f485eb04e209d41ff82d90006101426382710032075425a9333047a070a002c023000e0ffc09e800527b2018c16c86330006006403b82710982003c1f48023000600149ec813d00ee0064202840907fe018c16c800704e2003c017809d03a6076c3138225007a0b846e88b9d0ba22384697862f07ae0e8c3cb82d30df217bc0838110801f17ac13a819f009e003c59d89cd166e1bac06780f0801f003c10e4023827a00149ec801900ce0e0400383ff00c60b64001840504e200f4170806305b218dc31984530045001e1ff813d000a4f6403182d90c6e18cc00184530812101400c8271004e019c1c0803d000e008e2fb85f902ba008c29b845b07c208f2011c039043a0c64011802903cd001e0698edb0092055c1a186eb0066001c3c5878f03061fe463f89fd033631d2013c00301a60ffc09e800527b210242028225003202640cc801311be17dc2fc804107ae1e543cf874f0eda46749ec801311be01041df8127098209c403182870c4e114c01d809d0d7e030c0139059204640cc827820b0b5e024407d80610102172a01dc013024e18dc3198275010a0d340cf850f059e036401d402780820b9c013806c80730e8c01c839e807b004c8a2905328ae161a01dc0fd207d00e61ac8314804f02a4056401580264164173914a800b132400285db098a00f2002c005001a18d400a84c927b20ffc00b84c50132167432d8603096617a43d1826f00a60302002c00d08a618d400a859d0992196c03b85f7024618dc31983ff02f203541d3850f0ab6131425984cd05a60e9c2d3800d08a6035433780170876189c069839305b2004c01c88df28b6427c02083d30f3e1c9c002802702f64fec9d380a4804f01041e987950dee0efc89a90a11c76451c03083ef07da082c08084db019621840c58042800b009c00293a7030a11a453f4039809e15649fd93a7014a009a00ac4c50426132401e84b300be1314033808d002a4ecc0ba8165010e102426483ff011e00ec01c801b025a0b4c17a808b09ca003400b801304720254056408b811608f204ac09521ea23848958f8d02fa192a04acdc11b621e543e580951efe0ac47ca409584f6435c861809521a902b68978f9902223702052d1b9028230aa01cc4c5001a132400b863702ca167432d845b01ba180c2b6817f05a619bc069803900924e9c0ab405f898a021c2ce84c900be116c06e826f0c02003445084b3002e48ec28487e7035231da02fc05f098a019c046802f02ea0594043859d099217a406485fd0302003432480170076) (ReplayFast.packedGroup 4 0x1c41cf831101d2012a003c3ff01260024153813725b2131c265812f026a114c1ff800100d21c2c14d828f0c52029c00381a700020a3c03991970e16091c22983e307fa185c91d842f03aa002c0089457012e039c02a851d01d611aa008c14f17b5001e15383ff000e02fc1028173026a132c1478000800f0ffc8ac82a702120ff40e881d900c60fdc0008475247600446e8800680230ffc8ac82a703a2006c2d5400f8986017400784050166167c79d8edd088e4eb479c400fa426003c004805d20a5003e20184cb0012003c0098011043210141fb859f1e0a11ac89a8015229601642ca84b1228e04041c093ad02220d7c89e400f8166003c261805d00124502008c0090022017426191408023132c05983f7001212c400b85130b22096401a82190026151c173803f00221d143a687472266103437b870f0df2040c14140179f3611348a240118026016c01f8447227500260088017003e00743198637009a20fc00c8ef9004200242cf88a0804302ac01280e2803f007c0268627107e00741a58005002e008400788ac80430b4c79d907b230a0c742c887470df200841fb807a80434614732917c803f130c004401d8012017400bc3db0011004600182a68013005c001c163000615441ed840b0022003400485bd0b6a0c32004c0030aa2)) (q (ReplayFast.packedGroup 3 0x8740869187000e4f2419883830325004e00585e90c061684008800907ee0004034919707fa004c11d8125002a0c4415e942d000e01ba00ac0090bd2180c2d0812501364f24296846b0616112c13640138bd2180c2d09197001a0024009942d02ce2ce488e8341222d004e004800700ea15d47c540118036002e31b86330c6a0f6c2fb85f9001a114c0048027001608a40c3801100d216f405791970c1200a4058809b230e079c2d940118c6a0f6c01380090065002e1ed8635004e002401983db0c6a009c31b86330bee17e40068453001216f403980af232e153403580290c1201fc3458649092e07640e884570852) (q (ReplayFast.packedGroup 1 0x4007840a8003001c00483ff07ee48ec0004007800a18dc00483f70002002c9cf83f10c3600342298147232e01a42f480110146180c2d0801305a6) (ReplayFast.packedGroup 0 0x60a9c31a8001004e132400286350016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30304 : (runProg 6 (evenMask 217) (s30304,get4 s30304 0) p30304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h28 h36 h70 h84 h86 h88 h96 h100 h104 h106 h108 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,Z7118,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4872 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1854 100),(R Z5531 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z6402 u28 28),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4068 u76 76),Z7280,(R Z163 u36 36)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5053 u76 76) u112 112) u126 126),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2034,(R (R Z5805 u107 107) u124 124),Z2034,Z2034⟩,⟨Z3073,Z6567,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R Z4266 u86 86),Z7584,(R u1 Z415 1)⟩,⟨Z1328,(R Z5185 u124 124),Z1328,Z1328⟩,⟨Z2338,Z6028,Z2338,Z2338⟩,⟨Z3326,Z6763,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),(R Z4608 u112 112),(R Z7800 u104 104),(R u79 Z660 79)⟩,⟨Z1510,(R (R Z5305 u84 84) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R Z6960 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3847,Z7175,(R u65 Z26 65)⟩,⟨Z887,(R (R Z4919 u76 76) u124 124),Z887,Z887⟩,⟨Z1896,(R Z5580 u126 126),Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R Z6452 u28 28),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4118 u76 76) u126 126),(R Z7340 u28 28),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5077 u86 86) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),(R Z5835 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3175 u126 126),Z6619,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z473,Z4322,(R Z7640 u28 28),Z473⟩,⟨(R Z1366 u28 28),(R (R (R Z5204 u84 84) u86 86) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2362,(R Z6058 u70 70),Z2362,Z2362⟩,⟨Z3412,(R Z6821 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z697,(R Z4694 u112 112),Z697,Z697⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5329 u86 86) u96 96),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6204,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3642,(R Z6984 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7216,(R u1 Z44 1)⟩,⟨Z941,(R (R (R Z4950 u76 76) u86 86) u124 124),Z941,Z941⟩,⟨Z1928,(R (R Z5704 u112 112) u126 126),Z1928,Z1928⟩,⟨(R u49 Z2929 49),(R Z6492 u28 28),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z273,Z4158,Z7396,Z273⟩,⟨Z1265,(R Z5111 u112 112),Z1265,Z1265⟩,⟨(R u106 Z2172 106),Z5890,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3239 63),Z6672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4416 u124 124),(R (R Z7669 u28 28) u104 104),(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5231 u84 84) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6088 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,Z6878,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z731 15),(R Z4752 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5361 u86 86) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6246 u28 28),Z2647,Z2647⟩,⟨Z3690,(R (R Z7019 u70 70) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u96 96),Z7240,(R u1 Z104 1)⟩,⟨Z1037,(R Z5024 u76 76),Z1037,Z1037⟩,⟨Z1983,(R (R Z5740 u96 96) u107 107),Z1983,Z1983⟩,⟨Z2978,Z6536,Z2978,Z2978⟩⟩,⟨⟨Z353,(R (R Z4210 u84 84) u96 96),(R Z7437 u104 104),Z353⟩,⟨Z1305,(R (R Z5146 u96 96) u124 124),Z1305,Z1305⟩,⟨(R Z2212 u44 44),Z5972,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3266 63),(R Z6728 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,(R Z4520 u96 96),(R Z7717 u104 104),Z618⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2516 49),Z6128,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3530,(R Z6914 u70 70),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4788 u86 86) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1756 106),(R (R Z5389 u86 86) u126 126),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),Z6284,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,Z7067,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z7122,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4881 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5541 u96 96) u126 126),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2808 63),Z6412,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4088 u76 76),(R Z7295 u28 28),(R u100 Z174 100)⟩,⟨Z1141,(R Z5061 u84 84),Z1141,Z1141⟩,⟨Z2044,(R Z5810 u126 126),Z2044,Z2044⟩,⟨(R (R Z3096 u28 28) u44 44),Z6580,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4272 u86 86) u96 96),Z7591,(R u65 Z434 65)⟩,⟨Z1332,(R (R Z5189 u112 112) u126 126),Z1332,Z1332⟩,⟨Z2342,(R Z6035 u70 70),Z2342,Z2342⟩,⟨Z3351,Z6769,Z3351,Z3351⟩⟩,⟨⟨Z677,(R Z4636 u112 112),Z677,Z677⟩,⟨Z1514,(R (R (R Z5309 u84 84) u112 112) u126 126),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6176,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,(R Z6970 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7181 u104 104),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1901,(R (R Z5586 u124 124) u126 126),Z1901,Z1901⟩,⟨Z2865,(R Z6458 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z250,(R Z4126 u86 86),Z7349,Z250⟩,⟨Z1235,(R Z5083 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2115 106),(R (R (R Z5859 u107 107) u112 112) u126 126),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3196,(R Z6632 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z484 u42 42),Z4350,(R (R Z7645 u28 28) u104 104),(R Z484 u42 42)⟩,⟨Z1375,(R Z5208 u84 84),Z1375,Z1375⟩,⟨(R Z2369 u42 42),(R Z6064 u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3432,(R Z6828 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z713,(R Z4712 u112 112),Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5335 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6212,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3649,(R Z6991 u70 70),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7226,(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R Z4975 u76 76) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1935,(R Z5720 u96 96),Z1935,Z1935⟩,⟨(R u113 Z2943 113),Z6500,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4172,Z7422,(R u15 Z315 15)⟩,⟨Z1282,(R Z5127 u96 96),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5914,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3247 63),Z6700,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4448 u107 107),(R Z7682 u28 28),(R u15 Z530 15)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5249 u84 84),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2468,(R Z6098 u70 70),Z2468,Z2468⟩,⟨Z3491,(R Z6890 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z736 15),(R Z4767 u126 126),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5367 u86 86) u96 96) u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6254,Z2665,Z2665⟩,⟨Z3696,Z7037,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,Z7245,(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5028 u76 76) u126 126),Z1063,Z1063⟩,⟨Z1993,(R (R Z5747 u96 96) u112 112),Z1993,Z1993⟩,⟨(R Z2990 u42 42),Z6540,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z364,(R Z4234 u84 84),Z7452,Z364⟩,⟨Z1315,Z5160,Z1315,Z1315⟩,⟨Z2301,Z5988,Z2301,Z2301⟩,⟨(R u63 Z3270 63),Z6744,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4532 u96 96) u107 107),Z7733,(R u15 Z631 15)⟩,⟨Z1496,(R Z5282 u84 84),Z1496,Z1496⟩,⟨(R u49 Z2524 49),Z6136,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3538,(R Z6922 u70 70),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4798 u86 86) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),(R (R Z5396 u86 86) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6304 u28 28),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3741,Z7081,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7136,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4899 u112 112) u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1874,(R Z5555 u112 112),Z1874,Z1874⟩,⟨(R u63 Z2820 63),Z6428,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4100 u76 76) u107 107),(R Z7320 u28 28),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R Z5067 u84 84) u107 107),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2051 u36 36),(R (R Z5816 u124 124) u126 126),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3128 63),Z6599,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4294 u86 86),Z7611,(R u65 Z447 65)⟩,⟨Z1336,(R (R Z5194 u84 84) u86 86),Z1336,Z1336⟩,⟨Z2347,(R Z6042 u70 70),Z2347,Z2347⟩,⟨Z3359,(R Z6781 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z686,(R Z4674 u107 107),Z686,Z686⟩,⟨Z1518,(R Z5313 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2545 49),(R Z6188 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3619,(R (R Z6974 u28 28) u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,Z7187,(R u1 Z36 1)⟩,⟨Z917,(R (R Z4938 u76 76) u86 86),Z917,Z917⟩,⟨Z1913,(R Z5654 u96 96),Z1913,Z1913⟩,⟨(R Z2884 u24 24),(R (R Z6466 u28 28) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z263,Z4136,(R Z7355 u104 104),Z263⟩,⟨Z1248,(R (R Z5087 u86 86) u126 126),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5865 u112 112) u126 126),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3201 u54 54),(R Z6644 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4364 u124 124),(R (R Z7653 u28 28) u104 104),(R u106 Z495 106)⟩,⟨Z1382,(R Z5213 u84 84),Z1382,Z1382⟩,⟨(R u106 Z2379 106),(R Z6072 u70 70),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3439,Z6836,Z3439,Z3439⟩⟩,⟨⟨Z720,(R Z4728 u126 126),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5339 u86 86) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6224,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,(R Z6998 u70 70),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3922,(R Z7230 u28 28),Z88⟩,⟨Z969,(R (R Z5003 u76 76) u96 96),Z969,Z969⟩,⟨(R Z1945 u54 54),(R (R Z5724 u96 96) u126 126),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2953 113),Z6512,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u124 124),(R Z7426 u28 28),(R u79 Z331 79)⟩,⟨Z1287,Z5135,Z1287,Z1287⟩,⟨(R u106 Z2180 106),Z5930,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3254 127),(R Z6714 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4482,Z7693,(R (R Z562 u76 76) u107 107)⟩,⟨Z1470,(R (R Z5259 u84 84) u96 96),Z1470,Z1470⟩,⟨Z2478,Z6106,Z2478,Z2478⟩,⟨Z3498,(R Z6900 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4773 u84 84) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5371 u86 86) u96 96) u124 124),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2672 u36 36),Z6264,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3703,Z7043,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4048 u126 126),Z7251,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R (R Z5042 u76 76) u107 107),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R (R Z5751 u96 96) u126 126),Z2016,Z2016⟩,⟨(R u63 Z3019 63),Z6547,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4250 u84 84) u126 126),Z7485,(R Z378 u24 24)⟩,⟨Z1319,(R Z5164 u126 126),Z1319,Z1319⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨(R u63 Z3274 63),Z6751,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4540 u96 96) u112 112),(R Z7750 u104 104),(R u79 Z645 79)⟩,⟨Z1501,(R Z5287 u84 84),Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R Z6144 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,(R Z6929 u70 70),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z760 15),(R Z4824 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1797 100),(R (R Z5411 u86 86) u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),Z6311,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,(R Z7107 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7155 u104 104),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4910 u76 76) u96 96),Z864,Z864⟩,⟨Z1891,(R Z5564 u124 124),Z1891,Z1891⟩,⟨(R u127 Z2837 127),Z6446,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4108 u76 76) u112 112),(R Z7334 u28 28),(R u1 Z212 1)⟩,⟨(R u88 Z1161 88),(R (R Z5072 u84 84) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2056 u36 36),(R Z5828 u112 112),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R (R Z4306 u86 86) u124 124),(R Z7634 u28 28),Z455⟩,⟨Z1340,(R (R Z5199 u84 84) u86 86),Z1340,Z1340⟩,⟨Z2352,(R Z6052 u70 70),Z2352,Z2352⟩,⟨Z3378,Z6814,Z3378,Z3378⟩⟩,⟨⟨Z691,(R (R Z4686 u107 107) u124 124),Z691,Z691⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5318 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6195,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3635,(R (R Z6979 u28 28) u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z7195 u104 104),(R u1 Z40 1)⟩,⟨Z925,(R (R (R Z4946 u76 76) u86 86) u107 107),Z925,Z925⟩,⟨Z1923,(R (R Z5661 u96 96) u124 124),Z1923,Z1923⟩,⟨Z2912,(R Z6480 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z269,(R Z4146 u96 96),(R Z7379 u104 104),Z269⟩,⟨Z1260,Z5106,Z1260,Z1260⟩,⟨(R u106 Z2168 106),(R (R Z5870 u112 112) u126 126),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3233 63),Z6660,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4380 u96 96),(R (R Z7660 u28 28) u104 104),(R u106 Z505 106)⟩,⟨Z1389,(R Z5226 u84 84),Z1389,Z1389⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z6079 u70 70),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3458,(R Z6856 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R Z4742 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R (R Z5352 u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6236,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3680,(R Z7010 u70 70),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u76 76),(R Z7235 u28 28),(R u1 Z92 1)⟩,⟨Z986,(R (R Z5009 u76 76) u96 96),Z986,Z986⟩,⟨(R u118 Z1967 118),(R Z5729 u96 96),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2961,Z6524,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4190 u84 84) u86 86),(R Z7431 u28 28),(R u79 Z341 79)⟩,⟨Z1295,(R Z5140 u96 96),Z1295,Z1295⟩,⟨Z2203,(R Z5956 u70 70),Z2203,Z2203⟩,⟨(R u127 Z3258 127),(R Z6720 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4500 u112 112),Z7708,(R (R Z588 u28 28) u44 44)⟩,⟨Z1480,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6118,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,(R Z6907 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R Z4781 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u42 42),(R Z5385 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6272,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3719,(R Z7056 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4058 u76 76) u86 86),(R Z7265 u104 104),Z146⟩,⟨Z1081,(R (R Z5049 u76 76) u124 124),Z1081,Z1081⟩,⟨(R Z2028 u104 104),(R Z5792 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),Z6558,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4258 u86 86),(R Z7570 u28 28),Z406⟩,⟨Z1323,(R (R Z5179 u107 107) u112 112),Z1323,Z1323⟩,⟨Z2319,Z6016,Z2319,Z2319⟩,⟨Z3320,(R Z6757 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4548 u96 96) u124 124),Z7765,(R u79 Z656 79)⟩,⟨Z1505,(R (R Z5291 u84 84) u126 126),Z1505,Z1505⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3579,(R (R Z6939 u70 70) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4858 u96 96) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1847 100),Z5422,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 Z2791 118),(R Z6324 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3762,(R (R Z7111 u28 28) u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7119,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4874 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5533 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6404 u28 28),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4074 u76 76),Z7287,(R Z164 u36 36)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5056 u76 76) u124 124) u126 126),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2038,(R (R Z5806 u107 107) u126 126),Z2038,Z2038⟩,⟨Z3082,Z6568,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4269 u86 86) u96 96),Z7585,(R u1 Z421 1)⟩,⟨Z1329,(R Z5186 u126 126),Z1329,Z1329⟩,⟨Z2339,(R Z6030 u70 70),Z2339,Z2339⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨Z669,(R Z4616 u124 124),(R Z7802 u104 104),Z669⟩,⟨Z1511,(R (R Z5306 u84 84) u126 126),Z1511,Z1511⟩,⟨(R u113 Z2537 113),Z6170,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z6961 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3848,(R Z7176 u28 28),(R u65 Z27 65)⟩,⟨Z888,(R (R Z4920 u76 76) u126 126),Z888,Z888⟩,⟨Z1897,(R (R Z5582 u112 112) u124 124),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6454 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4119 u76 76) u126 126),(R Z7342 u28 28),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5079 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2105 u42 42),(R (R Z5853 u107 107) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3183,Z6620,Z3183,Z3183⟩⟩,⟨⟨(R Z481 u42 42),(R Z4326 u96 96),(R Z7642 u28 28),(R Z481 u42 42)⟩,⟨Z1369,(R (R Z5205 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2363,(R Z6060 u70 70),Z2363,Z2363⟩,⟨Z3417,(R (R Z6822 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z703,(R Z4696 u112 112),Z703,Z703⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5331 u86 86),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2576 113),(R Z6207 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3644,(R (R Z6985 u70 70) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z7217,(R u1 Z45 1)⟩,⟨Z943,(R (R (R Z4951 u76 76) u86 86) u126 126),Z943,Z943⟩,⟨Z1929,(R (R Z5707 u124 124) u126 126),Z1929,Z1929⟩,⟨(R u49 Z2930 49),Z6494,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z4160,(R Z7411 u28 28),Z300⟩,⟨Z1268,(R Z5113 u124 124),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5906 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3241 63),Z6691,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4420 u126 126),(R (R Z7670 u28 28) u104 104),(R u15 Z519 15)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5232 u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3467,Z6882,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z732 15),(R Z4757 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5362 u86 86) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6248 u28 28),Z2656,Z2656⟩,⟨Z3691,(R Z7031 u70 70),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4008 u96 96),(R Z7241 u104 104),(R u65 Z115 65)⟩,⟨Z1046,(R (R Z5025 u76 76) u112 112),Z1046,Z1046⟩,⟨Z1984,(R (R (R Z5742 u96 96) u107 107) u126 126),Z1984,Z1984⟩,⟨Z2980,Z6537,Z2980,Z2980⟩⟩,⟨⟨Z354,(R Z4222 u84 84),Z7440,Z354⟩,⟨Z1306,(R (R Z5147 u96 96) u126 126),Z1306,Z1306⟩,⟨(R Z2214 u44 44),Z5980,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3267 63),Z6731,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4522 u96 96),Z7727,(R u15 Z620 15)⟩,⟨Z1491,(R (R Z5279 u84 84) u107 107),Z1491,Z1491⟩,⟨(R u49 Z2517 49),Z6130,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3531,(R Z6917 u70 70),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z752 79),(R Z4790 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5392 u86 86),Z1765,Z1765⟩,⟨(R Z2724 u54 54),Z6290,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3735,(R Z7070 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,Z7124,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4890 u107 107) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5551,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2811 63),Z6416,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4090 u76 76),Z7296,(R u100 Z180 100)⟩,⟨Z1142,(R (R Z5062 u84 84) u96 96),Z1142,Z1142⟩,⟨Z2045,(R (R Z5812 u112 112) u124 124),Z2045,Z2045⟩,⟨(R (R Z3097 u28 28) u44 44),Z6587,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4282 u86 86),Z7593,(R u65 Z437 65)⟩,⟨Z1333,(R Z5191 u126 126),Z1333,Z1333⟩,⟨Z2343,(R Z6036 u70 70),Z2343,Z2343⟩,⟨Z3352,(R Z6772 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z678,(R Z4642 u124 124),Z678,Z678⟩,⟨Z1515,(R (R Z5310 u84 84) u124 124),Z1515,Z1515⟩,⟨Z2541,Z6184,Z2541,Z2541⟩,⟨Z3616,(R (R Z6971 u28 28) u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7182,(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4928 u76 76) u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1906,(R (R Z5602 u96 96) u107 107),Z1906,Z1906⟩,⟨Z2876,(R Z6460 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z255,(R Z4128 u86 86),Z7350,Z255⟩,⟨Z1236,(R (R Z5084 u86 86) u112 112),Z1236,Z1236⟩,⟨(R u106 Z2116 106),(R (R Z5861 u107 107) u126 126),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3198 u54 54),(R Z6639 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4354 u112 112),(R Z7646 u28 28),(R Z485 u42 42)⟩,⟨Z1376,(R Z5209 u84 84),Z1376,Z1376⟩,⟨(R Z2370 u42 42),(R Z6067 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3434,Z6829,Z3434,Z3434⟩⟩,⟨⟨Z716,(R (R Z4716 u112 112) u124 124),Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5336 u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6220,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3651,(R Z6993 u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7227 u28 28),(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R (R Z4977 u76 76) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1937,(R (R Z5721 u96 96) u112 112),Z1937,Z1937⟩,⟨(R u113 Z2946 113),Z6504,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4174 u112 112),(R Z7423 u28 28),(R u15 Z318 15)⟩,⟨Z1283,Z5129,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5918,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3248 127),Z6707,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4466 u126 126),(R Z7686 u28 28),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5250 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2469,(R Z6099 u70 70),Z2469,Z2469⟩,⟨Z3493,(R Z6891 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4768 u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5368 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),Z6255,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3697,Z7040,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u112 112),Z7247,(R u65 Z126 65)⟩,⟨Z1064,(R (R Z5032 u76 76) u112 112),Z1064,Z1064⟩,⟨Z1996,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1996,Z1996⟩,⟨(R u106 Z3001 106),(R Z6543 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z366,(R (R Z4238 u84 84) u112 112),Z7458,Z366⟩,⟨Z1316,(R Z5161 u112 112),Z1316,Z1316⟩,⟨Z2302,Z5990,Z2302,Z2302⟩,⟨(R u63 Z3271 63),Z6745,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4534 u96 96),(R Z7741 u104 104),(R u15 Z632 15)⟩,⟨Z1497,(R (R Z5283 u84 84) u124 124),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,(R Z6924 u70 70),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z757 79),(R Z4815 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5404 u86 86) u107 107) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6306,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3745,(R Z7095 u28 28),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,Z7144,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4900 u112 112) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,(R Z5557 u124 124),Z1879,Z1879⟩,⟨(R u63 Z2821 63),Z6436,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4102 u76 76),Z7331,(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R Z5068 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2052 u36 36),(R Z5823 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3138 63),Z6600,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4296 u86 86),(R Z7617 u104 104),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z5195 u84 84) u86 86),Z1337,Z1337⟩,⟨Z2348,(R Z6043 u70 70),Z2348,Z2348⟩,⟨Z3372,Z6782,Z3372,Z3372⟩⟩,⟨⟨Z688,(R Z4676 u107 107),Z688,Z688⟩,⟨Z1519,(R Z5314 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2549 49),Z6190,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R Z7190 u28 28),(R u1 Z37 1)⟩,⟨Z922,(R (R (R Z4941 u76 76) u86 86) u96 96),Z922,Z922⟩,⟨Z1918,(R Z5655 u96 96),Z1918,Z1918⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6467 u28 28) u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z266,Z4140,Z7358,Z266⟩,⟨Z1256,Z5093,Z1256,Z1256⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5867 u126 126),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3202 u54 54),(R Z6651 u104 104),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z502,(R Z4366 u126 126),(R Z7654 u28 28),Z502⟩,⟨Z1383,(R (R Z5218 u84 84) u112 112),Z1383,Z1383⟩,⟨(R u106 Z2381 106),(R (R Z6075 u70 70) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3449,Z6838,Z3449,Z3449⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4732 u124 124) u126 126),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5340 u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2624 113),Z6231,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3666,(R Z7000 u70 70),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3938,(R (R Z7231 u28 28) u104 104),(R u1 Z89 1)⟩,⟨Z973,(R (R Z5004 u76 76) u96 96),Z973,Z973⟩,⟨(R Z1948 u54 54),(R (R Z5726 u96 96) u107 107),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2955 113),Z6519,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4185 u126 126),(R (R Z7427 u28 28) u104 104),(R u79 Z334 79)⟩,⟨Z1288,(R Z5136 u124 124),Z1288,Z1288⟩,⟨(R u106 Z2181 106),Z5938,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3255 127),(R Z6715 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z567,(R Z4490 u107 107),Z7694,Z567⟩,⟨Z1471,(R (R Z5260 u84 84) u96 96),Z1471,Z1471⟩,⟨(R Z2479 u44 44),Z6108,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3500,(R Z6901 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R Z4775 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5372 u86 86) u96 96) u126 126),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2673 u36 36),(R Z6266 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3704,(R Z7046 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4050 u76 76),Z7253,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5043 u76 76) u107 107) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R (R (R Z5752 u96 96) u124 124) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),Z6548,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4254 u86 86),(R Z7567 u28 28),(R u88 Z385 88)⟩,⟨Z1320,(R Z5166 u107 107),Z1320,Z1320⟩,⟨Z2314,Z6000,Z2314,Z2314⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z6752 u28 28),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4542 u96 96),(R Z7751 u104 104),(R u79 Z646 79)⟩,⟨Z1502,(R (R Z5288 u84 84) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,(R (R Z6934 u28 28) u70 70),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z761 15),(R Z4850 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),(R (R Z5412 u86 86) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),Z6312,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3759,(R Z7108 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R Z7157 u104 104),(R u65 Z23 65)⟩,⟨Z875,(R Z4912 u76 76),Z875,Z875⟩,⟨Z1892,(R (R Z5573 u107 107) u112 112),Z1892,Z1892⟩,⟨(R u127 Z2840 127),Z6448,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u76 76),(R Z7335 u28 28),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5073 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5830 u124 124),Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R (R Z4308 u86 86) u124 124),(R Z7635 u28 28),Z459⟩,⟨Z1341,(R (R Z5200 u84 84) u86 86),Z1341,Z1341⟩,⟨Z2356,(R (R Z6054 u28 28) u70 70),Z2356,Z2356⟩,⟨Z3380,Z6817,Z3380,Z3380⟩⟩,⟨⟨Z694,(R (R Z4688 u107 107) u124 124),Z694,Z694⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z5323 u86 86) u112 112),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2571 113),Z6196,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3637,(R (R Z6981 u28 28) u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,Z7198,(R u1 Z41 1)⟩,⟨Z934,(R (R Z4947 u76 76) u86 86),Z934,Z934⟩,⟨Z1924,(R (R Z5662 u96 96) u126 126),Z1924,Z1924⟩,⟨(R u49 Z2920 49),(R Z6481 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z270,(R Z4148 u96 96),(R Z7380 u104 104),Z270⟩,⟨Z1261,Z5107,Z1261,Z1261⟩,⟨(R u106 Z2169 106),(R (R (R Z5871 u112 112) u124 124) u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3235 63),Z6663,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4404,(R Z7661 u28 28),(R Z506 u76 76)⟩,⟨Z1390,(R Z5227 u84 84),Z1390,Z1390⟩,⟨Z2401,(R Z6080 u70 70),Z2401,Z2401⟩,⟨Z3460,(R Z6865 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4747 u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5354 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2635 113),Z6242,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7012 u70 70),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3978,(R Z7237 u28 28),(R u1 Z100 1)⟩,⟨Z1023,(R (R (R Z5011 u76 76) u96 96) u126 126),Z1023,Z1023⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5730 u96 96) u124 124),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2965,Z6530,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4191 u84 84) u86 86),(R Z7433 u28 28),(R u79 Z343 79)⟩,⟨Z1296,(R Z5143 u96 96),Z1296,Z1296⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨(R u127 Z3260 127),(R Z6721 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4502,Z7709,(R (R Z589 u28 28) u44 44)⟩,⟨Z1481,(R (R Z5265 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u49 Z2512 49),Z6120,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3519,(R Z6909 u70 70),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4782 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5386 u86 86) u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2700,Z6278,Z2700,Z2700⟩,⟨Z3721,Z7057,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4060 u76 76) u86 86),(R Z7274 u104 104),Z149⟩,⟨Z1082,(R (R Z5050 u76 76) u126 126),Z1082,Z1082⟩,⟨Z2029,Z5793,Z2029,Z2029⟩,⟨(R u127 Z3057 127),Z6559,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4259 u86 86),(R (R Z7571 u28 28) u104 104),(R u1 Z408 1)⟩,⟨Z1325,(R Z5180 u107 107),Z1325,Z1325⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨Z3321,Z6758,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4550 u96 96) u126 126),Z7767,(R u79 Z657 79)⟩,⟨Z1507,(R (R (R Z5299 u84 84) u107 107) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2533 113),Z6160,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3589,(R Z6942 u70 70),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z765 15),Z4868,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1848 100),(R (R Z5463 u96 96) u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u118 Z2800 118) u126 126),Z6336,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,⟨Z3763,(R Z7114 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z7120,(R u1 Z5 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4875 u126 126),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5538 u96 96) u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6408,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z4078 u76 76) u96 96),Z7289,(R Z165 u36 36)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5057 u84 84) u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2039,(R Z5807 u112 112),Z2039,Z2039⟩,⟨(R (R Z3094 u28 28) u44 44),Z6572,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4270 u86 86) u96 96),Z7587,(R u1 Z424 1)⟩,⟨Z1330,(R Z5187 u112 112),Z1330,Z1330⟩,⟨Z2340,(R Z6032 u70 70),Z2340,Z2340⟩,⟨Z3328,(R Z6767 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4620 u126 126),(R Z7827 u104 104),Z671⟩,⟨Z1512,(R (R Z5307 u84 84) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2538 113),Z6172,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,(R Z6967 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7177,(R u65 Z28 65)⟩,⟨Z889,(R (R (R Z4921 u76 76) u84 84) u86 86),Z889,Z889⟩,⟨Z1899,(R (R Z5583 u112 112) u126 126),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z6455 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4120 u76 76) u126 126),Z7343,(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5080 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z5857 u107 107) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3184,Z6628,Z3184,Z3184⟩⟩,⟨⟨(R Z482 u42 42),(R Z4328 u96 96),(R Z7643 u28 28),(R Z482 u42 42)⟩,⟨Z1370,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1370,Z1370⟩,⟨Z2364,(R Z6062 u70 70),Z2364,Z2364⟩,⟨Z3418,(R Z6825 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z707,(R Z4704 u124 124),Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5332 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6208 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3645,(R Z6988 u70 70),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7223,(R u65 Z63 65)⟩,⟨Z960,(R Z4970 u76 76),Z960,Z960⟩,⟨Z1931,(R Z5717 u96 96),Z1931,Z1931⟩,⟨(R u49 Z2932 49),Z6495,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4168 u107 107),Z7413,(R u15 Z308 15)⟩,⟨Z1273,(R Z5114 u126 126),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5910,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3242 63),Z6692,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4426 u96 96),(R (R Z7672 u28 28) u104 104),(R u15 Z524 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5234 u84 84) u126 126),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6091 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3488,(R Z6884 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z733 15),Z4759,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5364 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,Z6250,Z2658,Z2658⟩,⟨Z3692,(R Z7033 u70 70),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,Z7242,(R u65 Z116 65)⟩,⟨Z1048,(R Z5026 u76 76),Z1048,Z1048⟩,⟨Z1989,(R (R Z5743 u96 96) u112 112),Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6538,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z357,(R (R Z4230 u84 84) u107 107),Z7441,Z357⟩,⟨Z1307,Z5157,Z1307,Z1307⟩,⟨Z2295,(R Z5982 u28 28),Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z6736 u28 28),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4524 u96 96),Z7729,(R u15 Z621 15)⟩,⟨Z1494,(R Z5280 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3533,(R (R Z6920 u28 28) u70 70),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z753 79),(R Z4791 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,(R (R Z5393 u86 86) u112 112),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6292,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3737,Z7071,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,Z7125,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5553 u107 107),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6420,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4092 u76 76),(R Z7300 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1148,(R Z5064 u84 84),Z1148,Z1148⟩,⟨Z2046,(R (R Z5813 u112 112) u126 126),Z2046,Z2046⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4290 u86 86) u107 107),Z7596,(R u65 Z440 65)⟩,⟨Z1334,(R (R Z5192 u124 124) u126 126),Z1334,Z1334⟩,⟨Z2344,(R Z6038 u70 70),Z2344,Z2344⟩,⟨Z3353,Z6775,Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4644 u124 124),Z680,Z680⟩,⟨Z1516,(R (R Z5311 u84 84) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z6185 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3617,(R (R Z6972 u28 28) u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7184,(R u65 Z34 65)⟩,⟨(R Z914 u84 84),(R (R Z4929 u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1911,(R (R Z5607 u96 96) u126 126),Z1911,Z1911⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6462 u28 28),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z261,Z4130,Z7352,Z261⟩,⟨Z1238,(R Z5085 u86 86),Z1238,Z1238⟩,⟨(R Z2135 u107 107),(R Z5863 u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R Z3199 u54 54),(R Z6640 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z491,(R Z4356 u112 112),(R Z7648 u28 28),Z491⟩,⟨Z1377,(R Z5210 u84 84),Z1377,Z1377⟩,⟨(R Z2373 u42 42),(R Z6068 u70 70),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3436,Z6833,Z3436,Z3436⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4718 u112 112) u126 126),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5337 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6222,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3661,(R (R Z6994 u70 70) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7228 u28 28),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z4978 u76 76) u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,(R Z5722 u96 96),Z1939,Z1939⟩,⟨(R u113 Z2947 113),(R Z6507 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4176 u112 112),(R Z7424 u28 28),(R u15 Z320 15)⟩,⟨Z1285,Z5130,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5922,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3249 127),Z6708,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4470 u96 96),Z7689,(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5254 u84 84) u112 112),Z1447,Z1447⟩,⟨(R Z2475 u44 44),(R Z6100 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3495,(R Z6893 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),(R Z4770 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),Z6256,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3699,(R Z7041 u28 28),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4036 u112 112),Z7249,(R u65 Z127 65)⟩,⟨Z1069,(R Z5033 u76 76),Z1069,Z1069⟩,⟨Z2001,(R (R (R Z5749 u96 96) u112 112) u126 126),Z2001,Z2001⟩,⟨(R (R Z3013 u124 124) u126 126),(R Z6544 u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4242 u84 84),Z7465,(R Z374 u24 24)⟩,⟨Z1317,Z5162,Z1317,Z1317⟩,⟨Z2303,Z5991,Z2303,Z2303⟩,⟨(R u63 Z3272 63),Z6747,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4536 u96 96),Z7744,(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5284 u84 84) u126 126),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6140,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,(R (R Z6925 u70 70) u104 104),Z3553,Z3553⟩⟩,⟨⟨Z758,Z4817,Z758,Z758⟩,⟨(R Z1788 u36 36),(R (R (R Z5407 u86 86) u107 107) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6308,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3746,Z7104,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7145 u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5558 u126 126),Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6439,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4104 u76 76),(R Z7332 u28 28),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R (R Z5069 u84 84) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2053 u36 36),(R (R Z5824 u107 107) u112 112),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3140 63),(R Z6603 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4298 u86 86) u112 112),Z7631,(R u65 Z450 65)⟩,⟨Z1338,(R (R Z5196 u84 84) u86 86),Z1338,Z1338⟩,⟨Z2350,(R Z6044 u70 70),Z2350,Z2350⟩,⟨Z3373,Z6790,Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R Z4678 u107 107) u112 112),Z689,Z689⟩,⟨Z1520,(R Z5315 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2550 49),Z6192,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3632,(R (R Z6976 u28 28) u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7191,(R u1 Z38 1)⟩,⟨Z923,(R (R Z4943 u76 76) u86 86),Z923,Z923⟩,⟨Z1920,(R (R Z5659 u96 96) u112 112),Z1920,Z1920⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z6468 u28 28) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z267,Z4142,Z7359,Z267⟩,⟨Z1257,Z5103,Z1257,Z1257⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5868 u124 124) u126 126),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3203 u54 54),(R Z6652 u104 104),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4368 u126 126),(R Z7657 u28 28),(R u106 Z503 106)⟩,⟨Z1387,(R Z5222 u84 84),Z1387,Z1387⟩,⟨Z2383,(R (R Z6076 u70 70) u104 104),Z2383,Z2383⟩,⟨Z3452,Z6844,Z3452,Z3452⟩⟩,⟨⟨(R Z722 u70 70),(R Z4733 u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5343 u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2632 113),Z6232,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3668,(R Z7006 u70 70),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3950 u107 107),(R Z7232 u28 28),(R u1 Z90 1)⟩,⟨Z974,(R (R (R Z5006 u76 76) u96 96) u107 107),Z974,Z974⟩,⟨(R u118 Z1956 118),(R Z5727 u96 96),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2956 113),Z6520,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4186 u126 126),(R Z7428 u28 28),(R u79 Z335 79)⟩,⟨Z1293,(R Z5137 u126 126),Z1293,Z1293⟩,⟨(R u106 Z2182 106),Z5942,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3256 127),(R Z6716 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,Z4494,Z7696,Z576⟩,⟨Z1478,(R (R (R Z5262 u84 84) u96 96) u107 107),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6111,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R (R Z6905 u28 28) u70 70),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),(R Z4776 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1735 u36 36),(R Z5382 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6268 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3706,Z7050,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,(R Z4052 u76 76),Z7254,Z139⟩,⟨(R Z1074 u86 86),(R (R (R Z5046 u76 76) u107 107) u126 126),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5790 u107 107),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4255 u86 86),(R Z7568 u28 28),(R u88 Z396 88)⟩,⟨Z1321,Z5167,Z1321,Z1321⟩,⟨Z2316,(R Z6003 u104 104),Z2316,Z2316⟩,⟨Z3317,Z6753,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R Z4544 u96 96),Z7755,(R u79 Z647 79)⟩,⟨Z1503,(R Z5289 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,(R Z6935 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z762 15),(R Z4851 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1817 u107 107),(R (R (R Z5413 u86 86) u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2745 113),Z6316,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3760,(R Z7109 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,Z7171,(R u65 Z24 65)⟩,⟨Z877,(R Z4916 u76 76),Z877,Z877⟩,⟨Z1893,(R Z5577 u112 112),Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R Z6449 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4116 u76 76) u124 124),(R (R Z7336 u28 28) u104 104),(R u65 Z232 65)⟩,⟨Z1181,(R Z5074 u86 86),Z1181,Z1181⟩,⟨Z2095,(R (R Z5833 u112 112) u124 124),Z2095,Z2095⟩,⟨(R u127 Z3165 127),Z6615,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z465,(R (R Z4310 u86 86) u126 126),(R (R Z7636 u28 28) u104 104),Z465⟩,⟨(R Z1363 u28 28),(R (R (R Z5202 u84 84) u86 86) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2357,(R (R Z6056 u28 28) u70 70),Z2357,Z2357⟩,⟨Z3395,(R Z6818 u28 28),Z3395,Z3395⟩⟩,⟨⟨Z695,(R (R Z4690 u107 107) u126 126),Z695,Z695⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5327 u86 86),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6200,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3639,(R Z6982 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7199,(R u1 Z42 1)⟩,⟨Z935,(R (R (R Z4948 u76 76) u86 86) u112 112),Z935,Z935⟩,⟨Z1925,(R Z5679 u126 126),Z1925,Z1925⟩,⟨(R u49 Z2921 49),(R Z6482 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z271,Z4153,Z7385,Z271⟩,⟨Z1262,(R Z5109 u107 107),Z1262,Z1262⟩,⟨(R u106 Z2170 106),Z5882,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3237 63),Z6664,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z512,(R Z4408 u112 112),(R Z7664 u28 28),Z512⟩,⟨Z1392,(R (R Z5229 u84 84) u107 107),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6086 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3462,(R Z6866 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4750 u76 76) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,(R Z5355 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6244,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7013 u70 70),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3982 u84 84),Z7238,(R u1 Z101 1)⟩,⟨Z1025,(R Z5021 u76 76),Z1025,Z1025⟩,⟨Z1977,(R (R Z5731 u96 96) u126 126),Z1977,Z1977⟩,⟨Z2966,Z6532,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),Z7434,(R u79 Z344 79)⟩,⟨Z1297,(R (R Z5144 u96 96) u112 112),Z1297,Z1297⟩,⟨(R Z2210 u44 44),Z5964,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4510 u126 126),(R Z7714 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1482,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z6121 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3524,(R (R Z6910 u70 70) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4783 u84 84) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5387 u86 86),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u49 Z2712 49),Z6280,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3722,(R Z7061 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z155,(R Z4062 u76 76),(R Z7275 u104 104),Z155⟩,⟨Z1084,(R (R Z5051 u76 76) u112 112),Z1084,Z1084⟩,⟨Z2032,(R Z5794 u124 124),Z2032,Z2032⟩,⟨(R u127 Z3062 127),Z6560,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4260 u86 86),(R Z7575 u28 28),(R u1 Z411 1)⟩,⟨Z1326,(R Z5183 u112 112),Z1326,Z1326⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3324,Z6760,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4552 u96 96) u126 126),(R Z7778 u104 104),(R u79 Z658 79)⟩,⟨Z1508,(R (R (R Z5302 u84 84) u107 107) u126 126),Z1508,Z1508⟩,⟨(R u113 Z2534 113),Z6166,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3591,(R Z6943 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z766 15),(R Z4870 u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5505 u112 112) u126 126),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6339,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,⟨Z3764,(R Z7115 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R Z7121 u104 104),(R u1 Z6 1)⟩,⟨Z811,Z4878,Z811,Z811⟩,⟨(R u100 Z1860 100),(R (R Z5540 u96 96) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2806,Z6410,Z2806,Z2806⟩⟩,⟨⟨(R Z167 u36 36),(R Z4086 u76 76),Z7291,(R Z167 u36 36)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨Z2040,(R Z5809 u124 124),Z2040,Z2040⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6576 u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4271 u86 86) u96 96),Z7589,(R u1 Z426 1)⟩,⟨Z1331,(R (R Z5188 u112 112) u124 124),Z1331,Z1331⟩,⟨Z2341,(R Z6034 u70 70),Z2341,Z2341⟩,⟨Z3335,Z6768,Z3335,Z3335⟩⟩,⟨⟨Z676,(R Z4626 u107 107),Z676,Z676⟩,⟨Z1513,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1513,Z1513⟩,⟨(R u113 Z2539 113),Z6175,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3614,(R Z6968 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7178,(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4923 u76 76) u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1900,(R Z5584 u124 124),Z1900,Z1900⟩,⟨Z2859,(R Z6456 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z244 u70 70),(R Z4122 u84 84),(R Z7346 u104 104),(R Z244 u70 70)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5082 u86 86) u107 107),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2108 u42 42),(R (R (R Z5858 u107 107) u112 112) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3189,(R Z6631 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R Z483 u42 42),(R Z4346 u107 107),(R Z7644 u28 28),(R Z483 u42 42)⟩,⟨Z1371,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1371,Z1371⟩,⟨Z2368,(R Z6063 u70 70),Z2368,Z2368⟩,⟨Z3420,(R Z6826 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z709,(R Z4708 u126 126),Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5334 u86 86) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6211,Z2594,Z2594⟩,⟨Z3647,(R Z6989 u70 70),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7224,(R u65 Z64 65)⟩,⟨Z961,(R Z4974 u76 76),Z961,Z961⟩,⟨Z1933,(R (R Z5719 u96 96) u107 107),Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z6496,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,Z7419,(R u15 Z309 15)⟩,⟨Z1274,Z5115,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5911,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3244 63),Z6699,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4436,(R Z7675 u28 28),(R u15 Z525 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5247 u84 84) u96 96),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6092 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3489,(R (R Z6889 u28 28) u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),Z4760,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5365 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,Z6252,Z2662,Z2662⟩,⟨Z3694,(R Z7035 u70 70),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,Z7244,(R u65 Z117 65)⟩,⟨Z1049,(R (R Z5027 u76 76) u124 124),Z1049,Z1049⟩,⟨Z1990,(R (R Z5746 u96 96) u126 126),Z1990,Z1990⟩,⟨(R Z2989 u42 42),Z6539,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z360,(R (R Z4231 u84 84) u107 107),Z7450,Z360⟩,⟨Z1308,(R Z5159 u107 107),Z1308,Z1308⟩,⟨Z2300,(R Z5984 u28 28),Z2300,Z2300⟩,⟨(R u63 Z3269 63),Z6737,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4530 u96 96) u107 107),Z7731,(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5281 u84 84) u112 112),Z1495,Z1495⟩,⟨(R u49 Z2520 49),Z6132,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3536,(R Z6921 u70 70),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4795 u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R Z5394 u86 86),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6302 u28 28),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3739,Z7072,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7127,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4897 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5554,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6424 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,(R (R Z4098 u76 76) u107 107),Z7304,Z194⟩,⟨(R Z1153 u24 24),(R Z5065 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2050,(R Z5814 u124 124),Z2050,Z2050⟩,⟨(R u63 Z3127 63),Z6592,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4292 u86 86) u107 107),Z7604,(R u65 Z446 65)⟩,⟨Z1335,(R (R Z5193 u84 84) u86 86),Z1335,Z1335⟩,⟨Z2345,(R Z6040 u70 70),Z2345,Z2345⟩,⟨Z3357,Z6778,Z3357,Z3357⟩⟩,⟨⟨Z684,(R Z4648 u126 126),Z684,Z684⟩,⟨Z1517,(R (R (R Z5312 u84 84) u124 124) u126 126),Z1517,Z1517⟩,⟨(R u49 Z2544 49),(R Z6186 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3618,(R (R Z6973 u28 28) u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7185,Z35⟩,⟨(R Z915 u86 86),(R (R (R Z4933 u76 76) u84 84) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1912,(R (R Z5649 u112 112) u126 126),Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6464 u28 28),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z262,Z4132,Z7354,Z262⟩,⟨Z1247,(R (R Z5086 u86 86) u124 124),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3200,(R Z6643 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z492 106),(R Z4362 u124 124),(R Z7649 u28 28),(R u106 Z492 106)⟩,⟨Z1381,(R (R Z5211 u84 84) u96 96),Z1381,Z1381⟩,⟨(R Z2374 u42 42),(R Z6071 u70 70),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3437,Z6835,Z3437,Z3437⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4720 u112 112) u126 126),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5338 u86 86) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6223,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3663,(R Z6997 u70 70),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3902,(R Z7229 u28 28),(R Z87 u70 70)⟩,⟨(R Z967 u84 84),(R Z4994 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,(R (R Z5723 u96 96) u124 124),Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R Z6508 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4178,(R Z7425 u28 28),(R u79 Z328 79)⟩,⟨Z1286,(R Z5134 u112 112),Z1286,Z1286⟩,⟨(R u106 Z2179 106),(R Z5926 u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3253 127),(R Z6713 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4472 u96 96),(R Z7690 u104 104),(R u79 Z555 79)⟩,⟨Z1452,(R (R Z5257 u84 84) u126 126),Z1452,Z1452⟩,⟨(R Z2477 u44 44),Z6104,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3496,(R Z6898 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R Z4772 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R Z5370 u86 86) u96 96),Z1712,Z1712⟩,⟨(R Z2671 u36 36),Z6260,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3701,Z7042,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u124 124),(R Z7250 u104 104),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R (R Z5035 u76 76) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2003,(R (R Z5750 u96 96) u124 124),Z2003,Z2003⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4248 u84 84) u124 124),(R Z7471 u104 104),(R Z377 u24 24)⟩,⟨Z1318,(R Z5163 u124 124),Z1318,Z1318⟩,⟨Z2304,Z5992,Z2304,Z2304⟩,⟨(R u63 Z3273 63),Z6749,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z643,(R (R Z4538 u96 96) u112 112),Z7745,Z643⟩,⟨Z1500,(R (R Z5286 u84 84) u107 107),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6143 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3560,(R Z6928 u70 70),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z759 15),(R Z4822 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R (R Z5408 u86 86) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3756,Z7106,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7151,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4907 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5562 u112 112),Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6440,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4106 u76 76) u112 112),(R Z7333 u28 28),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),(R (R Z5071 u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2055 u36 36),(R (R Z5826 u107 107) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3162 127),(R Z6604 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4302 u86 86),(R Z7633 u28 28),(R u65 Z452 65)⟩,⟨Z1339,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1339,Z1339⟩,⟨Z2351,(R Z6050 u70 70),Z2351,Z2351⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩,⟨⟨Z690,(R (R Z4680 u107 107) u112 112),Z690,Z690⟩,⟨Z1532,(R (R Z5316 u86 86) u96 96),Z1532,Z1532⟩,⟨(R u49 Z2551 49),Z6194,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3633,(R (R Z6978 u28 28) u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7192,(R u1 Z39 1)⟩,⟨Z924,(R (R Z4944 u76 76) u86 86),Z924,Z924⟩,⟨Z1922,(R Z5660 u96 96),Z1922,Z1922⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6472 u28 28),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z268,Z4144,(R Z7370 u104 104),Z268⟩,⟨Z1259,(R Z5104 u96 96),Z1259,Z1259⟩,⟨(R u106 Z2167 106),(R (R Z5869 u112 112) u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3232 63),Z6659,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4374,(R Z7659 u28 28),(R u106 Z504 106)⟩,⟨Z1388,(R (R Z5224 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u106 Z2392 106),(R Z6078 u70 70),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4740 u76 76) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1629 u28 28),(R Z5344 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2633 113),Z6234,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3672,(R (R Z7009 u70 70) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R Z7234 u28 28),(R u1 Z91 1)⟩,⟨Z980,(R (R (R Z5008 u76 76) u96 96) u112 112),Z980,Z980⟩,⟨(R u118 Z1958 118),(R (R Z5728 u96 96) u112 112),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2958 113),Z6523,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4188 u126 126),(R Z7430 u28 28),(R u79 Z340 79)⟩,⟨Z1294,(R Z5139 u96 96),Z1294,Z1294⟩,⟨(R u106 Z2187 106),Z5950,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3257 127),(R (R Z6719 u28 28) u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4498 u112 112),Z7702,(R Z587 u44 44)⟩,⟨Z1479,(R (R Z5263 u84 84) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3506,(R Z6906 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4780 u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5384 u86 86) u107 107),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2685 100),Z6270,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3716,Z7052,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4054 u76 76) u84 84),Z7256,Z141⟩,⟨Z1075,(R (R Z5047 u76 76) u112 112),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z5791,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4257 u86 86),(R Z7569 u28 28),(R (R Z401 u70 70) u104 104)⟩,⟨Z1322,(R Z5171 u126 126),Z1322,Z1322⟩,⟨Z2318,Z6008,Z2318,Z2318⟩,⟨Z3318,Z6754,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4546 u96 96) u124 124),Z7763,(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5290 u84 84) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3578,(R Z6936 u70 70),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4855 u96 96) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5414 u86 86) u112 112) u126 126),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u118 Z2782 118),Z6320,(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3761,(R Z7110 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,Z7173,(R u65 Z25 65)⟩,⟨Z885,(R (R Z4917 u76 76) u112 112),Z885,Z885⟩,⟨Z1894,(R Z5579 u124 124),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6450 u28 28),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4117 u76 76) u126 126),(R Z7339 u28 28),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5076 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2096,(R (R Z5834 u112 112) u126 126),Z2096,Z2096⟩,⟨(R u127 Z3166 127),Z6616,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z471,(R (R Z4312 u86 86) u126 126),(R Z7639 u28 28),Z471⟩,⟨(R Z1364 u28 28),(R (R Z5203 u84 84) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2358,(R Z6057 u70 70),Z2358,Z2358⟩,⟨Z3397,(R Z6819 u28 28),Z3397,Z3397⟩⟩,⟨⟨Z696,(R (R Z4692 u107 107) u126 126),Z696,Z696⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5328 u86 86),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6203,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3641,(R Z6983 u70 70),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R Z7215 u28 28),(R u1 Z43 1)⟩,⟨Z940,(R (R Z4949 u76 76) u86 86),Z940,Z940⟩,⟨Z1926,(R Z5683 u112 112),Z1926,Z1926⟩,⟨(R u49 Z2926 49),(R Z6484 u28 28),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z272,Z4155,Z7392,Z272⟩,⟨Z1264,Z5110,Z1264,Z1264⟩,⟨(R u106 Z2171 106),Z5886,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3238 63),Z6671,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4414 u124 124),(R (R Z7667 u28 28) u104 104),(R u15 Z513 15)⟩,⟨Z1393,(R Z5230 u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6087 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3463,Z6871,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z730 15),(R Z4751 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6245 u28 28),Z2645,Z2645⟩,⟨Z3689,(R (R Z7018 u70 70) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,Z7239,(R u1 Z103 1)⟩,⟨Z1027,(R (R Z5023 u76 76) u107 107),Z1027,Z1027⟩,⟨Z1978,(R (R (R Z5739 u96 96) u107 107) u112 112),Z1978,Z1978⟩,⟨Z2976,Z6535,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),(R Z4206 u84 84),Z7436,(R u79 Z346 79)⟩,⟨Z1298,(R Z5145 u96 96),Z1298,Z1298⟩,⟨(R Z2211 u44 44),Z5968,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6727 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4512 u126 126),(R Z7715 u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1483,(R (R (R Z5267 u84 84) u96 96) u126 126),Z1483,Z1483⟩,⟨(R u49 Z2515 49),(R Z6124 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3528,(R Z6913 u70 70),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z750 79),(R Z4785 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5388 u86 86) u124 124),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u49 Z2717 49),Z6282,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3724,Z7065,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z158,(R Z4064 u76 76),(R Z7277 u104 104),Z158⟩,⟨Z1093,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1093,Z1093⟩,⟨Z2033,(R (R Z5803 u107 107) u112 112),Z2033,Z2033⟩,⟨(R (R Z3068 u107 107) u124 124),Z6566,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4263 u86 86),(R Z7577 u28 28),(R u1 Z414 1)⟩,⟨Z1327,Z5184,Z1327,Z1327⟩,⟨Z2331,Z6027,Z2331,Z2331⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R Z4600 u107 107),(R Z7799 u104 104),(R u79 Z659 79)⟩,⟨Z1509,(R (R Z5303 u84 84) u112 112),Z1509,Z1509⟩,⟨(R u113 Z2535 113),Z6167,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3594,(R (R Z6959 u28 28) u70 70),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z767 15),Z4871,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5521 u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6340,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3765,(R Z7117 u28 28),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30304 ok30304)
