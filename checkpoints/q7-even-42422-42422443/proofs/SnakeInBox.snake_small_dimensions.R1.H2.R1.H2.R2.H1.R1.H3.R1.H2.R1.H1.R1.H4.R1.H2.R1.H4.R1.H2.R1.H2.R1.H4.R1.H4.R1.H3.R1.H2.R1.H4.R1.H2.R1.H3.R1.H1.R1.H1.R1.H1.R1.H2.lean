import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 13825065012) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 1004418177973239864) (lf 1646665) (lf 1646665)) (node (lf 68727597867123) (lf 12616957988) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84122371432583) (lf 13826023502) (lf 84122371432583) (lf 84122371432583)) (node (lf 1908921) (lf 8043708253324154880046) (lf 1908921) (lf 1908921)) (node (lf 1728595) (lf 9002641686692668473352) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 8560181060790966075442) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187983) (lf 9298140877041540218896) (lf 1187983) (lf 1187983)) (node (lf 64325524299813) (lf 1117010363385823296) (lf 64325524299813) (lf 64325524299813)) (node (lf 140752589668512) (lf 6789068428839538032652) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 13288308806) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598984) (lf 119857237147676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 12818939916) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241481) (lf 93468420816916) (lf 15638241481) (lf 15638241481)) (lf 3506491))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 109963645616186) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 107764958068804) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 884772) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 117660831105076) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 117653516058676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400341) (lf 1044909887320260616) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609606975676) (lf 7305793459875714990136) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5570453523) (lf 119856968712216) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 9298140907827865796680) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 91268860657676) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 884828) (lf 3375377) (lf 3375377))) (node (node (lf 1946378251) (lf 7379517370382741323804) (lf 1946378251) (lf 1946378251)) (node (lf 516155) (lf 12819005460) (lf 516155) (lf 516155)) (node (lf 68727060930661) (lf 828743701471100948) (lf 68727060930661) (lf 68727060930661)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 131954818023496) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 1044946177043005514) (lf 1663173) (lf 1663173)) (node (lf 9150697582724241866934) (lf 107763280150566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094371930122) (lf 9150269686876188377104) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1433745) (lf 1008926169741606964) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 7231952413996934955016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105567) (lf 7305793462074738245692) (lf 2105567) (lf 2105567))) (node (node (lf 86321931657363) (lf 963853888912785432) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 8265123247394833252438) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 846753701934104588) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 51129237069837) (lf 8265042150715703230492) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 1564708) (lf 1614019) (lf 1614019)) (node (lf 16175194287) (lf 8560199058696801173524) (lf 16175194287) (lf 16175194287)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 89620667170844) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 131956428636256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1974479) (lf 127556167467100) (lf 1974479) (lf 1974479)) (node (lf 1153058410315284664) (lf 6936804531906789441586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 131951059927056) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 9298059835337991585850) (lf 31339638579237) (lf 31339638579237)) (node (lf 1567305453124927516) (lf 882780301003620360) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067521) (lf 103361341521980) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282175639) (lf 8265069170114444247064) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 765686709819359240) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 9003056020057410568204) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 846764701413228692) (lf 9298239962830412316700) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630687899719) (lf 1004403883919212594) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990771) (lf 828760191729549348) (lf 1990771) (lf 1990771)) (lf 3293533)))) (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 16107044916) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 882808887433527356) (lf 57729259970569) (lf 57729259970569)) (node (lf 112434676557187077582389300) (lf 891820483057057828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 7305577260705321746440) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2072701) (lf 11946131506) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 6715317487938654404632) (lf 10805715085) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 1135026961187029056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 942187) (lf 666609717912698892) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 1044943972449714246) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462601) (lf 138548935098396) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311925) (lf 1044940126306500620) (lf 68723839311925) (lf 68723839311925)) (node (lf 9150666052579048063176) (lf 7231925398996240449556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 13422362688) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 107764958199876) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986896983) (lf 1099005860212703268) (lf 7986896983) (lf 7986896983))) (node (node (lf 11476787339) (lf 123156241842240) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 138546787123252) (lf 61026049810471) (lf 61026049810471)) (node (lf 16376283284) (lf 91268592222216) (lf 16376283284) (lf 16376283284)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891))) (node (node (lf 14161191059) (lf 138548666662936) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8043744299713359953998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 16375513196) (lf 3522833) (lf 3522833))) (node (node (lf 6107127827) (lf 9297978754052024352796) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 122605479362580) (lf 1564855) (lf 1564855)) (node (lf 1639378441600868458) (lf 103364025614356) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375433))) (node (node (node (lf 10000375941) (lf 900809545336029200) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 123159127523406) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 122609640243282) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 7231952432688632627242) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537279629) (lf 7379400270195359711248) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 1080963973643763766) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 828737105475076104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 9002893916859104002108) (lf 2056415) (lf 2056415))) (node (node (lf 10537345173) (lf 1134990677303001112) (lf 10537345173) (lf 10537345173)) (node (lf 11511308769138242404376) (lf 8855446081551400173658) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 51131384569869) (lf 7896134290838605381660) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 14966030372) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023)) (lf 3227987))) (node (node (node (lf 7305658333200028598407) (lf 1335348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282290311) (lf 138554572243056) (lf 12282290311) (lf 12282290311)) (node (lf 13893181585) (lf 134155384815724) (lf 13893181585) (lf 13893181585)) (node (lf 2056315) (lf 828760195219259442) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 900799095143563280) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 9298167921729048674362) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 9002902895471056437256) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 9002902928456405270596) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282159239) (lf 8265123213309972791320) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 909832137216704520) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642341) (lf 882786895388770324) (lf 66528037642341) (lf 66528037642341)) (lf 3506479)) (node (node (lf 270363) (lf 11677466670) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 1004410480989077554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 11945787428) (lf 7718199347) (lf 7718199347)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 1564823) (lf 109963377180726) (lf 1564823) (lf 1564823)) (node (lf 128106595147973) (lf 1099000917242314812) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104933028083) (lf 1098986069003108388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13490135177) (lf 16644333688) (lf 13490135177) (lf 13490135177)) (node (lf 10994736881380117200906) (lf 1008906378532012084) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698602707) (lf 9002677715489687502856) (lf 14698602707) (lf 14698602707)) (node (lf 68727329235005) (lf 1098976173398655026) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187977) (lf 95667712540696) (lf 1187977) (lf 1187977)) (node (lf 65424767508519) (lf 1135039055815114816) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 945832893064970252) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 13556875338) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 85766202359836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685099164) (lf 122605478903828) (lf 12685099164) (lf 12685099164)) (node (lf 7181262891) (lf 801722103706828820) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 15033172032) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 909835989198389318) (lf 14698537163) (lf 14698537163)) (node (lf 16712130791) (lf 6936777503711955402790) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 1008919577168183374) (lf 13624500363) (lf 13624500363)) (node (lf 11745452199) (lf 1135017065582231604) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 93467615510536) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 909828285973217336) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 7895990173451506008088) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9298122896727891165262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 7748461250260765179916) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 12550643867) (lf 927827290380304412) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 122606955348004) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211051) (lf 7305793440084505690132) (lf 7584211051) (lf 7584211051)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (node (lf 1315106069256880132) (lf 123159664394326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 1826908) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710125199416) (lf 8560136020396645777450) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154255887) (lf 95667175669776) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 8265069186607118663734) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868826) (lf 846751502910849032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 111063291478076) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9298239996915272777818) (lf 16711622809) (lf 16711622809)) (node (lf 16040927463) (lf 111060070252556) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 103914386186389) (lf 8265105201110486532124) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 14966636582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70926084186217) (lf 765703198936973348) (lf 70926084186217) (lf 70926084186217)) (lf 3473751))) (node (node (node (lf 13745036271621) (lf 12483584058) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875364007) (lf 1008901980485484590) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974473) (lf 6936606350433440595976) (lf 1974473) (lf 1974473)) (node (lf 8389615675) (lf 8560136024794692288562) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 1008885487811166224) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 963883575726948416) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 9127690248) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 13154091076) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759301641) (lf 95667980976156) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 1044940126038065160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196222757368004680) (lf 1044916484390027284) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424565)) (node (node (lf 221207) (lf 123156980039726) (lf 221207) (lf 221207)) (node (lf 127007083520135) (lf 12819251250) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443662515) (lf 1098976173398310948) (lf 16443662515) (lf 16443662515)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 945863680263340100) (lf 15638012101) (lf 15638012101)) (node (lf 16980582645) (lf 13556596772) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885787659) (lf 109955995164724) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 900822184887795764) (lf 129205167022219) (lf 129205167022219)) (node (lf 14698569875) (lf 846751500763168776) (lf 14698569875) (lf 14698569875)) (node (lf 139105067245757) (lf 103366441533496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1812111379) (lf 10201071640) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 8265069196502723313736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 76973061996556) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 9003056054142271029322) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278472) (lf 981870486713958428) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551150198940) (lf 1004410478975811604) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250155) (lf 6936804515414115024916) (lf 16846250155) (lf 16846250155)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15100813457) (lf 113263120072776) (lf 15100813457) (lf 15100813457)) (node (lf 14698504331) (lf 945866978798223434) (lf 14698504331) (lf 14698504331)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559941) (lf 684626311687372816) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452263) (lf 1080977167783411764) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 97865662087176) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138689183988937637950) (lf 12348915768) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931263069331474) (lf 819738698689445912) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136309) (lf 9298140911126400680014) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693605) (lf 9002839847275296391180) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 12550627467) (lf 1080949679992602652) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 122608700391460) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 108861583835156) (lf 7449731119) (lf 7449731119)) (lf 3293515))) (node (node (node (lf 10134560903) (lf 1080953530968047640) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 123159932829786) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 1826924) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956283577) (lf 8560199070791429079082) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301985295) (lf 109960827043856) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 9150593966940080570422) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 7748515291257270468616) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 127555966140476) (lf 2105473) (lf 2105473))) (node (node (lf 5838675991) (lf 1116976278525181976) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 9298276029010826690656) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 9396125708) (lf 16040911047) (lf 16040911047)) (lf 3309863)) (node (node (lf 103914654638221) (lf 9150566931048665137180) (lf 103914654638221) (lf 103914654638221)) (node (lf 1876165) (lf 12819185706) (lf 1876165) (lf 1876165)) (node (lf 1657395039200706664) (lf 828755793682972708) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490139))) (node (node (node (lf 9740205138888510980100) (lf 1597504) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1908903) (lf 1008901980485582894) (lf 1908903) (lf 1908903)) (node (lf 1974417) (lf 76974940848136) (lf 1974417) (lf 1974417)) (node (lf 16980599003) (lf 107764085456946) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971768328) (lf 7896134284241535614992) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 1117005965339246656) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401457348640) (lf 9003056017858387312648) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17248952545) (lf 1044942872938086468) (lf 17248952545) (lf 17248952545))) (node (node (lf 84626873552489231146975240) (lf 10469507100) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 882810539720867852) (lf 1548349) (lf 1548349)) (node (lf 15638257865) (lf 7231871355800711905300) (lf 15638257865) (lf 15638257865)) (lf 3506487)) (node (node (lf 778255) (lf 12214255668) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 105015306715186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 101161244229668) (lf 16846315699) (lf 16846315699)) (lf 3228003))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 14362001460) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 12819300408) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727597867109) (lf 103360267517988) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731907719) (lf 14362632278) (lf 9731907719) (lf 9731907719)) (node (lf 1908873) (lf 8265069182209072152622) (lf 1908873) (lf 1908873)) (node (lf 63228026216531) (lf 666607514057605128) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250171) (lf 9002902918560800620594) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 9298167898639304491024) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325524299797) (lf 1008926169741606976) (lf 64325524299797) (lf 64325524299797)) (node (lf 876645) (lf 7231790286609372577804) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 127556637229126) (lf 3260675) (lf 3260675))) (node (node (lf 10330428900450345582600) (lf 123155772080156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860085) (lf 9396019212) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803273) (lf 8560054943508725055508) (lf 136905372803273) (lf 136905372803273)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 113262180548666) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 107758515617860) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147507) (lf 16375513124) (lf 8121147507) (lf 8121147507))) (node (node (lf 9597722763) (lf 119859854393396) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 123151745286196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443285653) (lf 74774038741000) (lf 16443285653) (lf 16443285653)) (node (lf 140754468946108) (lf 107764488110136) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8855446071655795523656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 93467883945996) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 16375513180) (lf 3440913) (lf 3440913))) (node (node (lf 3959660571) (lf 8043600157037493141532) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 9932890132) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 828743702544842772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 136352864600136) (lf 352291) (lf 352291)) (node (lf 1663117) (lf 111057922941002) (lf 1663117) (lf 1663117)) (node (lf 2039929) (lf 108862791794726) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 85771570872336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1974447) (lf 1080987063388209204) (lf 1974447) (lf 1974447)) (node (lf 1794139) (lf 7305739390291907379208) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 107764756545596) (lf 2105535) (lf 2105535))) (node (node (lf 10268876947) (lf 1008889885857579032) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023605) (lf 9298140915524447191126) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241477) (lf 8560136003903971360780) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 33537050976269) (lf 8855337961075482624028) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 778276) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 9932865556) (lf 16040943823) (lf 16040943823)) (lf 3490127))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 12282355879) (lf 136354475212896) (lf 12282355879) (lf 12282355879)) (node (lf 1695889) (lf 7248535644) (lf 1695889) (lf 1695889)) (node (lf 1121531563521933496) (lf 7453313365971596410930) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 136349106503696) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 7896134307331279798330) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 9002893888271801679880) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1098981670956793916) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429659287) (lf 8855364980474223640600) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 882810539452432392) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870068535266164902) (lf 801722100888141844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 846764701413228684) (lf 9298275991627431346204) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56630687948871) (lf 860290894866645042) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 846774590507466788) (lf 7852679251) (lf 7852679251)) (lf 3342685)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 1564827) (lf 16643981364) (lf 1564827) (lf 1564827)) (node (lf 1477237857281687620) (lf 1004410481660166204) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13724918087124272316468) (lf 13153894436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (node (lf 58827831894059) (lf 9150593962542034059310) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 81372987424776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727732084845) (lf 127555295051826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805715085) (lf 702645109048705048) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1080987063388209216) (lf 1499191) (lf 1499191)) (node (lf 942115) (lf 846753699786424332) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 9003056051943247773766) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 783712101364776988) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311901) (lf 76973062479884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 7305712375291212873748) (lf 1925227) (lf 1925227)) (lf 3473729))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 6509830161) (lf 13825065024) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 107759388057668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896951) (lf 134148204101668) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 131952334995520) (lf 13624270987) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 927851479636181044) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134154513055892) (lf 6789167505832317108232) (lf 134154513055892) (lf 134154513055892)) (node (lf 1056887) (lf 108863999754296) (lf 1056887) (lf 1056887))) (node (node (lf 12013723795) (lf 783709901536215064) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8265105228598277226574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 127550597431388) (lf 3178773) (lf 3178773))) (node (node (lf 6107389979) (lf 7379535384781250838556) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 81371108990996) (lf 1564847) (lf 1564847)) (node (lf 1639378441399517284) (lf 846758099980615700) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 927831143100301328) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 131955220676686) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339946054) (lf 1099000918718709842) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13872528070710259515448) (lf 101166478721066) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246853) (lf 8043483056850111528976) (lf 10537246853) (lf 10537246853)) (node (lf 32439284441139) (lf 1116992771199598646) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 7231970428395444469768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 108864268189756) (lf 2056383) (lf 2056383))) (node (node (lf 10268876933) (lf 819738699360550936) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 9150593986731289870426) (lf 12416639129) (lf 12416639129)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 85837127663781805736280084) (lf 8043708243428550230044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259681833026) (lf 14966161444) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040714415) (lf 81371108966420) (lf 16040714415) (lf 16040714415)) (lf 3277139))) (node (node (node (lf 1122313) (lf 548916) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 138555109113976) (lf 15503646887) (lf 15503646887)) (node (lf 16175079631) (lf 5460866824533992112136) (lf 16175079631) (lf 16175079631)) (node (lf 8389615731) (lf 9002839868166017318962) (lf 8389615731) (lf 8389615731))) (node (node (lf 7600842263877932630150) (lf 1008885487811067920) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 981894675969933376) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 111059801817096) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 111063828348996) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642887) (lf 8855446045267516456984) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 12818907144) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454227529) (lf 891794094777729044) (lf 62129454227529) (lf 62129454227529)) (lf 3522863)) (node (node (lf 270359) (lf 109962840309806) (lf 270359) (lf 270359)) (node (lf 118211393167559) (lf 891817741525762098) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577896691) (lf 97862709297188) (lf 16577896691) (lf 16577896691)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 1826967) (lf 113261912113206) (lf 1826967) (lf 1826967)) (node (lf 110514274869385) (lf 891820491177246788) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114419) (lf 13288128548) (lf 16712114419) (lf 16712114419))) (node (node (lf 7379382255801213173892) (lf 16644595832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 1080963973643681844) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309215443) (lf 765686706262540296) (lf 16309215443) (lf 16309215443)) (node (lf 68726792364093) (lf 1044932977333436466) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319057) (lf 10200973336) (lf 1319057) (lf 1319057)) (node (lf 30239992635415) (lf 1135043453861691456) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 9395535884) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 134153975529546) (lf 3260681) (lf 3260681))) (node (node (lf 720660063086346376) (lf 900805692213329948) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16912982202) (lf 1004396185324437524) (lf 16912982202) (lf 16912982202)) (node (lf 16040943819) (lf 8560090972305744085012) (lf 16040943819) (lf 16040943819)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 15100813469) (lf 16107044928) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 14966898758) (lf 15772278987) (lf 15772278987)) (node (lf 16712130775) (lf 7231925408891845099558) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 1080977171206242382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 963883575726948404) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248672278) (lf 6936777487219280986120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007727) (lf 8560199078488010473528) (lf 1007727) (lf 1007727))) (node (node (lf 29139004497941) (lf 8264925054926368129048) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 8265123242996786741326) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 101164465455116) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 14698127515) (lf 963856087936139292) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 122607492284452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047)) (lf 3162443))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 131955757547606) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 15571083368) (lf 16040714443) (lf 16040714443)) (node (lf 136905775554793) (lf 107763548586026) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301739535) (lf 9664102416) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 8855401025763917086774) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331803290) (lf 8560136001704948105224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958111) (lf 909830484996472892) (lf 1958111) (lf 1958111))) (node (node (lf 1677910035) (lf 927825091357048856) (lf 1677910035) (lf 1677910035)) (node (lf 136351858475160) (lf 9298276025712291807322) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577798375) (lf 8560199054298754662412) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 103914386186381) (lf 8855401011470265925660) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221259480481796) (lf 882810541734133802) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657386792662171752) (lf 846767993437601828) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539287))) (node (node (node (lf 40133315338245) (lf 524323) (lf 40133315338245) (lf 40133315338245)) (node (lf 8486322024707295297670) (lf 1080959575597154350) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646737) (lf 7231754255613330292744) (lf 1646737) (lf 1646737)) (node (lf 8255135803) (lf 846774593728774194) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224988445433233416) (lf 1116971880478670864) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538930286629) (lf 981897974504865856) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827023) (lf 134149546344456) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 127556503011396) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143619751945) (lf 10469408796) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 76972189581324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803303) (lf 81371108507668) (lf 136905372803303) (lf 136905372803303)) (lf 3506485)) (node (node (lf 221199) (lf 131953073193006) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 14966734898) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880275) (lf 846777889042399268) (lf 16577880275) (lf 16577880275)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 136351656640566) (lf 2214830105) (lf 2214830105)) (node (lf 13490495625) (lf 13154902084) (lf 13490495625) (lf 13490495625)) (node (lf 16712114405) (lf 14093533220) (lf 16712114405) (lf 16712114405))) (node (node (lf 5033271307) (lf 113254932578339) (lf 5033271307) (lf 5033271307)) (node (lf 837765199679471754) (lf 1135009369000722484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 882780298319003656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719037) (lf 846777891189915704) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 8265105225299742343240) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990887) (lf 1098955282677268492) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 14093615186) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635262088) (lf 1008892084880834588) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16912982172) (lf 909808494965243924) (lf 16912982172) (lf 16912982172)) (node (lf 15772246187) (lf 7453313349478921994260) (lf 15772246187) (lf 15772246187)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837687255184) (lf 117661166649416) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15772246155) (lf 13557555274) (lf 15772246155) (lf 15772246155)) (node (lf 16577781975) (lf 103365233573926) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887580933094851559428) (lf 6715299469142098378768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452239) (lf 1135020364117164084) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568553951430) (lf 8560090965708674318344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 134152767569976) (lf 2105595) (lf 2105595))) (node (node (lf 10182836929063844724740) (lf 83567179104280) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558553) (lf 8855446074954330406990) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 7231970430594467725324) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 14698111115) (lf 1116978477548437532) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 111057050353700) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 8560181044298291658772) (lf 16175194347) (lf 16175194347)) (lf 3342667))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 131956025983066) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 16376127604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641238713) (lf 11409260586) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 113259361976336) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 9298276005921082507318) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 107761266884616) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 12617351228) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 8265042148516679974936) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 107764958093380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015)) (lf 3326247)) (node (node (lf 103914386137229) (lf 8855446047466539712540) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613957) (lf 14966669354) (lf 1613957) (lf 1613957)) (node (lf 1974511) (lf 882798990016725028) (lf 1974511) (lf 1974511)) (lf 3178845))) (node (node (node (lf 9740205143286557491204) (lf 13423108168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 1080959575597252654) (lf 12416508041) (lf 12416508041)) (node (lf 16175079625) (lf 630578720796672008) (lf 16175079625) (lf 16175079625)) (node (lf 16980598971) (lf 8560172053591711318066) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956877) (lf 8043708236831480463376) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 1135020364117164096) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695200) (lf 666609713080860684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157563659344281824) (lf 9003056050843736145988) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10330320810210796666888) (lf 109961632350236) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026805) (lf 882782499154460684) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803301) (lf 91269397528596) (lf 136905372803301) (lf 136905372803301)) (lf 3522871)) (node (node (lf 86441664369572614215221262) (lf 12482723892) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 122607492759602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 101162317971492) (lf 16309182643) (lf 16309182643)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 14630469684) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 14966784056) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727597867061) (lf 1044938474622779428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268778631) (lf 14631067738) (lf 10268778631) (lf 10268778631)) (node (lf 15637880969) (lf 9298086850338686091310) (lf 15637880969) (lf 15637880969)) (node (lf 50033618214931) (lf 6567707497755597504520) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846119099) (lf 111062620389426) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 85772107743256) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 1080983764853276736) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 13288439878) (lf 3285391) (lf 3285391))) (node (node (lf 84122774184073) (lf 131951865233436) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 14966423564) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081641) (lf 6789203541226405904404) (lf 16712081641) (lf 16712081641)) (lf 3375425))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 131953878499386) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 122608700588100) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147479) (lf 134148203970596) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 102265520652346) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 131948912050228) (lf 1433647) (lf 1433647)) (node (lf 16376283332) (lf 1098953083654012936) (lf 16376283332) (lf 16376283332)) (node (lf 139105000128700) (lf 882806688208945208) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 9150593976835685220424) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 8560054939110678544396) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 15570141288) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 8855256896282189807644) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 14966489108) (lf 516143) (lf 516143)) (node (lf 13429788193594314408036) (lf 9002839851673342902292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 138551887888456) (lf 417827) (lf 417827)) (node (lf 1613965) (lf 14966997074) (lf 1613965) (lf 1613965)) (node (lf 66528306077753) (lf 134151559610406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206980094371930116) (lf 702640710196887568) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1974417) (lf 981884780365217846) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 101164197019656) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 882808887232200764) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 1080947480969248792) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119897) (lf 8855446079352376918102) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547845) (lf 846753703007846412) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 51129237020685) (lf 9150485866255372320796) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 1826852) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791)) (lf 3539279))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 138553498501216) (lf 11745419399) (lf 11745419399)) (node (lf 15101190345) (lf 134155384815708) (lf 15101190345) (lf 15101190345)) (node (lf 1153058410315186360) (lf 101167015591986) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 819734300642934800) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 8265069188806141919290) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 108860778528776) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 108864805060676) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159251) (lf 8265105198911463276568) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 1004410478170505224) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 828743699055018004) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 846763051944411276) (lf 11677368366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834057990151) (lf 882810542271004722) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 882803388063301668) (lf 7852679219) (lf 7852679219)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1826971) (lf 16912449588) (lf 1826971) (lf 1826971)) (node (lf 12101532526851584983048) (lf 12819333180) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13724936101522781798452) (lf 1044942872669356068) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268844169) (lf 16107462768) (lf 10268844169) (lf 10268844169)) (node (lf 10994520702000933650442) (lf 100059853537332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512451469747699730) (lf 8559955857719852957704) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329366109) (lf 11946262578) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187981) (lf 8264843990133075312664) (lf 1187981) (lf 1187981)) (node (lf 31339772796967) (lf 1117015860944044096) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 882782497342259212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 13556744266) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 8855220867485170778140) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810909) (lf 1099000914021089292) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315742795) (lf 7453286327881157722132) (lf 7315742795) (lf 7315742795)) (lf 3506497))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 14362001472) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 122608700719172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986667575) (lf 6936741474914936373286) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 138549404860480) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 1008916274136809524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134154513055892) (lf 6936741458422261956616) (lf 134154513055892) (lf 134154513055892)) (node (lf 1056879) (lf 8560181064089500958776) (lf 1056879) (lf 1056879))) (node (node (lf 12013756563) (lf 783709902341521432) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8855401038958056620110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 1099005860212736104) (lf 3277077) (lf 3277077))) (node (node (lf 10537361555) (lf 9297996768450533867548) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 122605479493652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1639378441600868452) (lf 846758101054357524) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 1080953530431176720) (lf 13221666949) (lf 13221666949)) (node (lf 1315079680977813508) (lf 136353267253326) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12322920488879339945998) (lf 1564764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872496543863466164280) (lf 7231970447087142141994) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 702640716170477700) (lf 8264843985735028801552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610018867) (lf 1135007169977516086) (lf 63225610018867) (lf 63225610018867)) (node (lf 1126021967331868874) (lf 7305757404690416893960) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023663) (lf 891816086486958140) (lf 2023663) (lf 2023663))) (node (node (lf 10537312389) (lf 8264961083723387158552) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 9298167939321234718810) (lf 16711622839) (lf 16711622839)) (node (lf 7047274535) (lf 108861046964236) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 85837127663781805736280076) (lf 8855364982673246896156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459205866317692932) (lf 134155384815652) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8855513644349823500462) (lf 1044916484659019796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063))) (node (node (node (lf 13745036271623) (lf 1597492) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503515783) (lf 95661807009838) (lf 15503515783) (lf 15503515783)) (node (lf 15101190289) (lf 630578717038575624) (lf 15101190289) (lf 15101190289)) (node (lf 8389615723) (lf 103366038880306) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187857) (lf 1134986279256490000) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1008916274136809536) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843423) (lf 9127559176) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 8560199085085080240196) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429905047) (lf 9298167903037351002136) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 14966390792) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642313) (lf 9932406804) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 270351) (lf 113261375242286) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 909832140035276850) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846332147) (lf 1044932977064558628) (lf 16846332147) (lf 16846332147)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 117659958689846) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 909834889686761540) (lf 13490512009) (lf 13490512009)) (node (lf 16980549875) (lf 1044943972181000228) (lf 16980549875) (lf 16980549875))) (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 1116992771199516724) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134419) (lf 801715503818375176) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658288700) (lf 9003056040948131495986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 7896134315027861192776) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 76971988254732) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 1044946171204436042) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278484) (lf 927827290380206108) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138551150198940) (lf 1004400583371014164) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943787) (lf 801722104780570644) (lf 16040943787) (lf 16040943787)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 10805780625) (lf 16643981376) (lf 10805780625) (lf 10805780625)) (node (lf 13893197963) (lf 108864469696582) (lf 13893197963) (lf 13893197963)) (node (lf 16712130743) (lf 97867675353126) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 1117024659922944112) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 981897974504865844) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 7231925392399170682888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974959) (lf 12348784696) (lf 974959) (lf 974959))) (node (node (lf 83417800140907063963435012) (lf 9150368770466037219352) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 8855419053356566134862) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 828739303424589836) (lf 7852630117) (lf 7852630117)) (lf 3473689)) (node (node (lf 12550627475) (lf 981870486714056732) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 122608163455012) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 89620398735384) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 136353804124246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714439) (lf 1564780) (lf 16040714439) (lf 16040714439)) (node (lf 136905775554745) (lf 8560172049193664806954) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301723147) (lf 100065222246416) (lf 5301723147) (lf 5301723147)) (node (lf 837769598262853778) (lf 8265123229802647207990) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 7305793433487435923464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 115461338054716) (lf 1958079) (lf 1958079))) (node (node (lf 1677910023) (lf 1008889885857677336) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 9150666047623862812768) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 9395994636) (lf 15638257863) (lf 15638257863)) (lf 3162407)) (node (node (lf 88521223348365) (lf 9150548916650155622428) (lf 88521223348365) (lf 88521223348365)) (node (lf 1646789) (lf 882798991828877354) (lf 1646789) (lf 1646789)) (node (lf 1657395039200723052) (lf 11140382756) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 1335360) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515687) (lf 927837185984954414) (lf 1515687) (lf 1515687)) (node (lf 1974497) (lf 7453115184498247565320) (lf 1974497) (lf 1974497)) (node (lf 16980599027) (lf 9002857882564526833714) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784716) (lf 1134986279256588304) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538930286613) (lf 1008919572671742016) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843297) (lf 74774039199752) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 13154222148) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759285257) (lf 100066027552796) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 860285394758287372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835915977) (lf 1098959680723779604) (lf 136904835915977) (lf 136904835915977)) (lf 3359031)) (node (node (lf 188431) (lf 136351119769646) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 105015306584114) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577880243) (lf 909828284765110308) (lf 16577880243) (lf 16577880243)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 138550679928886) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 13154115652) (lf 15638012041) (lf 15638012041)) (node (lf 16980549861) (lf 753700) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885902347) (lf 113254932701236) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064422562) (lf 109955995140148) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443400389) (lf 891787497707962376) (lf 16443400389) (lf 16443400389)) (node (lf 140754468946164) (lf 8560136028093227171896) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5570207763) (lf 113259898847256) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 8265123239698251857992) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 6936723446222775697420) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 1044950569519480914) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1134992876326256668) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1004413777510744084) (lf 1564735) (lf 1564735)) (node (lf 1126030764498567338) (lf 7748461254658811691028) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 119860189937736) (lf 1335331) (lf 1335331)) (node (lf 129207314768011) (lf 14966931530) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781943) (lf 846767995585265702) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 684626312492679184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 1080981565829988404) (lf 131403384971431) (lf 131403384971431)) (node (lf 999917328870719638) (lf 9002812823478508863496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105591) (lf 101162318266424) (lf 2105591) (lf 2105591))) (node (node (lf 10182836931262867980292) (lf 900803493190074392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 9150593980134220103758) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 7748479264659274694668) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 14698373275) (lf 1134992876326354972) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 122609103093796) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 891794097328144404) (lf 16175194343) (lf 16175194343)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 136354072559706) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695945) (lf 16375513183) (lf 1695945) (lf 1695945)) (node (lf 1153058410315284712) (lf 127554758180906) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956871) (lf 117657408552976) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 900822184887844922) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 882780299929878536) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 134153036005436) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893331) (lf 7896134288639582126104) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 860264503768612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 76973062455308) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 9150593952646429409308) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 93464864456746) (lf 1630279) (lf 1630279)) (node (lf 1974505) (lf 11408850980) (lf 1974505) (lf 1974505)) (lf 3244381))) (node (node (node (lf 9740205143287027277830) (lf 13423370312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637733513) (lf 1116988373153087534) (lf 15637733513) (lf 15637733513)) (node (lf 15101141137) (lf 8559919828922833928200) (lf 15101141137) (lf 15101141137)) (node (lf 16846315739) (lf 9002893911361545863218) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956877) (lf 8265069165716397735952) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 1008923970718318656) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450695200) (lf 6124985642184786214924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 111063962566726) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598996) (lf 113260167282716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 1004410478438940684) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835899593) (lf 8560036929110215540756) (lf 136904835899593) (lf 136904835899593)) (lf 3277113)) (node (node (lf 1319067) (lf 524340) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 1099000916571226162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224480056519836713138) (lf 1098979471933243428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 15033172020) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 1099000916973879352) (lf 57729259986953) (lf 57729259986953)) (node (lf 13724936103172250681444) (lf 1098981670956531748) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490004103) (lf 14631329882) (lf 13490004103) (lf 13490004103)) (node (lf 127555698213000) (lf 8265105211006091182126) (lf 127555698213000) (lf 127555698213000)) (node (lf 63227757748243) (lf 7231790284410349322248) (lf 63227757748243) (lf 63227757748243)) (node (lf 9298289549712696230074) (lf 115460666966066) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 702645108243398680) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025198314593337380) (lf 1117012562409111616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 942183) (lf 8559955859918876213260) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 108858899660870) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 136349911810076) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738221977629) (lf 76972190040076) (lf 35738221977629) (lf 35738221977629)) (node (lf 16712016073) (lf 6936777493816350752788) (lf 16712016073) (lf 16712016073)) (lf 3408193))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 138550948364346) (lf 6509830169) (lf 6509830169)) (node (lf 58829979607051) (lf 1044942878508122180) (lf 58829979607051) (lf 58829979607051)) (node (lf 8121147447) (lf 127550597431332) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 1135009371618508858) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 136347495432244) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 7231871349203642138632) (lf 14094467220) (lf 14094467220)) (node (lf 140754468896956) (lf 8560172056890246201400) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9298167929425630068808) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990851) (lf 6936777489418304241676) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 134155988795496) (lf 3490065) (lf 3490065))) (node (node (lf 3959644179) (lf 9150404801462079504412) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 81370236551188) (lf 1564859) (lf 1564859)) (node (lf 1639371844329750628) (lf 7231970434992514236436) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 89619861864464) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 117661569302606) (lf 1368227) (lf 1368227)) (node (lf 13557596300) (lf 115455097012306) (lf 13557596300) (lf 13557596300)) (node (lf 13872528070710259515496) (lf 6936777505910978658346) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537246859) (lf 702640711002193936) (lf 10537246859) (lf 10537246859)) (node (lf 16107552912) (lf 1008906378532094006) (lf 16107552912) (lf 16107552912)) (node (lf 51133398212635) (lf 8560117987306438590472) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 8560172059089269456956) (lf 2056431) (lf 2056431))) (node (node (lf 86321931657349) (lf 1116976278525083672) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023577) (lf 9150593984532266614870) (lf 66524816023577) (lf 66524816023577)) (node (lf 134155989721284) (lf 9002857861673805905932) (lf 134155989721284) (lf 134155989721284)) (lf 3522847)) (node (node (lf 51131384569877) (lf 9298059818845317169180) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 6376095780) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 9932996628) (lf 16040911055) (lf 16040911055)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 426019) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 136355548954736) (lf 15503581351) (lf 15503581351)) (node (lf 16174932169) (lf 127556167499880) (lf 16174932169) (lf 16174932169)) (node (lf 1153058410180968632) (lf 8560118010396182773810) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 79169132593168) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 9298140900131284402234) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 891787500258377736) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 891820485607211076) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642899) (lf 8855401009271242670104) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 891817738707189768) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642343) (lf 846758097832935444) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 846764701413179532) (lf 100067235512366) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217785703672605851654) (lf 882803389875388466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255332403) (lf 891810587452260388) (lf 8255332403) (lf 8255332403)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 12214337590) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 103360469106748) (lf 13490512069) (lf 13490512069)) (node (lf 13724936103172250566708) (lf 107759387836452) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13490069641) (lf 16107724912) (lf 13490069641) (lf 13490069641)) (node (lf 10994736874783047434250) (lf 927841584031383604) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512453668770955282) (lf 666607518889443336) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366077) (lf 134152364916786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805715081) (lf 8855139800492854706200) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 1135030259721961536) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 909804095509135372) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 127556905664586) (lf 3178761) (lf 3178761))) (node (node (lf 101715094446217) (lf 819740897712701468) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 81370236092436) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 97866467393556) (lf 7315742763) (lf 7315742763)) (lf 3522881))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 10805813401) (lf 14630469696) (lf 10805813401) (lf 10805813401)) (node (lf 12175328519691862294538) (lf 1099000917779185732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130803) (lf 7231889380094826070054) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 1080973872671359048) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 1080973869248479284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376168596) (lf 7231889363602151653384) (lf 16376168596) (lf 16376168596)) (node (lf 1056863) (lf 111063023042616) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 7600842268271616311320) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 9150548944137946316878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 7453313345080875483148) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 10537361547) (lf 900805692213428252) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 1099000914557960212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1957999) (lf 9002857866071852417044) (lf 1957999) (lf 1957999)) (lf 3490121))) (node (node (node (lf 882786900221427845) (lf 1116982327450206224) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1315106070263537698) (lf 138552290541646) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12322920488879339913230) (lf 778332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872528070710259417144) (lf 103365502009386) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140973575) (lf 9297861653864642740240) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 8265042165009354391606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999919527894007962) (lf 103363220307976) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 8560181066288524214332) (lf 2023647) (lf 2023647))) (node (node (lf 702645114753925252) (lf 8855256894083166552088) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614297241) (lf 9150666044325327929434) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 891789699281633292) (lf 6912794663) (lf 6912794663)) (lf 3260709)) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940559313576148996) (lf 12819152934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1974385) (lf 9003056024455457079316) (lf 1974385) (lf 1974385)) (lf 3424599))) (node (node (node (lf 40133315338247) (lf 12215148598) (lf 40133315338247) (lf 40133315338247)) (node (lf 100617059360903) (lf 963865983540690990) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843401) (lf 6789032397843495747592) (lf 1843401) (lf 1843401)) (node (lf 8389615707) (lf 846774592655032370) (lf 8389615707) (lf 8389615707))) (node (node (lf 9346855575561) (lf 8264961079325340647440) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 1135017065582231616) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827035) (lf 127552476479496) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 115461874925636) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 9298239960631389061144) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 105012488011784) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282160193960349040712) (lf 81370034765844) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227955)) (node (node (lf 778273) (lf 117659421818926) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 1004418177570586674) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662547) (lf 97863783039012) (lf 16443662547) (lf 16443662547)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 123157516910646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147913) (lf 909834883244310596) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104933028069) (lf 1098987168514752548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1812045835) (lf 109955995041827) (lf 1812045835) (lf 1812045835)) (node (lf 129204361715851) (lf 1135007169977434164) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309248211) (lf 828737101985251336) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672121417788) (lf 7231970454783723536440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 8043708267617806041160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 1044912086343516172) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 1044946171472969802) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 963856087936040988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138551150198940) (lf 1004406080929234964) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 9002812830075578630164) (lf 16846250187) (lf 16846250187)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 16912449600) (lf 15100813465) (lf 15100813465)) (node (lf 15772377291) (lf 1044943978019749958) (lf 15772377291) (lf 15772377291)) (node (lf 16577880279) (lf 6936804525309719674918) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559947) (lf 83572547584016) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 1008919572671742004) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 7305712368694143107080) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 127555697705016) (lf 909407) (lf 909407))) (node (node (lf 10182728842672787832836) (lf 9297942723055982067736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772813337) (lf 9150566958536455831630) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693637) (lf 828739304498331660) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 14698111123) (lf 1008892084880932892) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 107758515421220) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991)) (lf 3260747))) (node (node (node (lf 9597689991) (lf 1008895936929988632) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 884831) (lf 13893165199) (lf 13893165199)) (node (lf 141303956283625) (lf 111062083518506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301723143) (lf 9664200720) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620322978) (lf 8855446061760190873654) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 7453367386077380771848) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 12617220156) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691192343) (lf 1080947480969347096) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 9298240000213807661152) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831)) (lf 3211559)) (node (node (lf 103914654638229) (lf 8855419025868775440412) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490495621) (lf 1004410480452206634) (lf 13490495621) (lf 13490495621)) (node (lf 1657395039200723048) (lf 91266713174052) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391835))) (node (node (node (lf 9739988966106397196292) (lf 548928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 963865983540789294) (lf 1368201) (lf 1368201)) (node (lf 1843345) (lf 7748263089678137262088) (lf 1843345) (lf 1843345)) (node (lf 16980599019) (lf 7305793456577180106802) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971784712) (lf 8265042144118633463824) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524332597) (lf 1080977167783411776) (lf 64325524332597) (lf 64325524332597)) (node (lf 1585337444088922204) (lf 1044909887589253128) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249018081) (lf 134153572876356) (lf 17249018081) (lf 17249018081))) (node (node (lf 31338296188937) (lf 102265050841116) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227823600260169882) (lf 1004403881369075724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016103) (lf 6567788569145960087572) (lf 16712016103) (lf 16712016103)) (lf 3424567)) (node (node (lf 778263) (lf 138550143057966) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 97862910967858) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315731) (lf 12348489764) (lf 16846315731) (lf 16846315731)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 12482773050) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 14966882372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135043461982863588) (lf 15570108452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033385995) (lf 113262784528436) (lf 5033385995) (lf 5033385995)) (node (lf 1053937981793255562) (lf 113254932676660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14161584277) (lf 9127100424) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975676) (lf 9002857885863061717048) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422773267) (lf 117657945423896) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 8855419050058031251528) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 7231871351402665394188) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 15570108508) (lf 3326221) (lf 3326221))) (node (node (lf 1946378259) (lf 819740898383806492) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 1004418175557320724) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 101165002326036) (lf 68727060930667) (lf 68727060930667)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 123158724870216) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 111057050501194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577650871) (lf 846767996659007526) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206973497100812292) (lf 8264825971336519286800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959233624260750) (lf 1135024762163740724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 6936804508817045258248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105583) (lf 1098979471933538360) (lf 2105583) (lf 2105583))) (node (node (lf 10182836931263069331460) (lf 927825091356950552) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279136281) (lf 9298167932724164952142) (lf 66524279136281) (lf 66524279136281)) (node (lf 6778560549) (lf 103363488743436) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 122609640030244) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 837759151358033948) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 138553095848026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1843407) (lf 16376389748) (lf 1843407) (lf 1843407)) (node (lf 9445854497302812360888) (lf 11409391658) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 123154966773776) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 8265042167208377647162) (lf 33538930286643) (lf 33538930286643)) (node (lf 1567320846489067610) (lf 8560172030501967134728) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067553) (lf 1044938474623041596) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893319) (lf 8043708241229526974488) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 122604673597448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 1044912086612508684) (lf 16577781927) (lf 16577781927)) (lf 3244331)) (node (node (lf 720662262378037388) (lf 9150666010240467468316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 1044940128319766570) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105585) (lf 1044928579017981988) (lf 2105585) (lf 2105585)) (lf 3277149))) (node (node (node (lf 9740205143287027277828) (lf 13825761358) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515657) (lf 8265042160611307880494) (lf 1515657) (lf 1515657)) (node (lf 1080987069697294480) (lf 630578721870413832) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315707) (lf 108863597101106) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956873) (lf 8265123208911926280208) (lf 9731956873) (lf 9731956873)) (node (lf 33538661720085) (lf 1080981565829988416) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922144) (lf 6567707499954620760076) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 115462009143366) (lf 3187075) (lf 3187075))) (node (node (lf 10330428896601853558792) (lf 117658213859356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 891817738975625228) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016101) (lf 6789167512429386874900) (lf 16712016101) (lf 16712016101)) (lf 3359035)) (node (node (lf 1319063) (lf 13422362676) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004410481391730744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 882808885621522468) (lf 2007157) (lf 2007157)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p24411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20cc39c81a3039620c433886950fce20e43bf82f106b94046228843e86bb0e841ae435f87420d7a264c4e7099112ce27484b2896b13a425a444b89d6112a227c4eb089d10ae1de842a885f0ef42174429877a10a2247c3bf091d13ee27284fa89ef139427b44f989ca13e2800c24920013fe61168ff89fe70e9c7f94f5989de3d62280c4ed0a013f0e2788fc29fcf09247f34fdd874e3f727eac0c91fa93e563768f949f7716447dd4fad8bf63eb27bfc5391efd403e1198f8e9ed3092c7b44673874219ca7c4c3bb1f11125e27784969ea70e9c7a942bf87560afa22dc4f308b50a6e124829a853f092414f429d84920a72266c4ef099910fe1e2843e92a3092c4a8432b87520caa197c3a9065d0cc61d4833086ef0e9c1bb4371874e0dc21b7c3a706dd09ce12382728543092415042d584960b5216cc24b05b1126e1e3849a87fb0f0c1fe44c189e2130225fc4f1097d0ca61d48328865b0ea419642dd84960b7216bc24b05ad0b6e12582da8547092415143ff87860ffa1fdc3c307f50fde1e183f687f30f0c1fc44bb89e212ea25ec4f10979135627784d489a313bc26844cf89de133a269c4ef09a53ff61e18ffc9ff70d3c7fd4fcf84923f3a7b1c4f11ec5079e12581e69edf0ea47b7500d8a82187a805c17d20131fac399c8270e65401e0a48192a00b00fc1e850038a36187a3bbc8270eed182e305879b103d400615980a9053d3ffe02d8067083d3ff6033856107fd039607280e100590f461dc83d09ff70ea431a816106593fe627286ed09f51cf611087f303961e4439e4ff7845a3fa27fac23503213fce33d837089ff139427f4ff18b7a16ec2954fef875205841944fed8fd6209641388249fd71af4362869c9fd3139437684fb1f2e0eca7f3c3c50b3614aa7f2c0490b590dce1d383729fc707f410381908a0308dc28047638f061d8a7f0cfdf045e081c0f0455f8abe156c36b4fdf845e06427eec67b06e53f6e2c782431f013e463788f909007200c38ac7e50e293f6611a81989e9f175c3b2cf4f0ec93f5e06882ae9fab08c41c78fd086eb0e9c1ba4fd3874e19ec1ba4fd18362078a7e7c59b01620a827e6c6db0c0a1a5249dc93b1f8d3f2e2988570851b090c04c828c9f9317242e2852a9f8f090c04c82909e07107c22a83fe952b2a5477984071dc92a9e79d841e952b10242028f02928f34cc0ba8d0488a7114c21f493b8eba1c6249cc94b127224ec5468347152924ee19d833f154d24e64a5894712720cf449d4fc58d8a1aec3324fc382c612fa7e0c3a70bda17c41bb4fbf80760f4a7dec1fd040e064a7ddc24301420a421e9c53707a51e6e3f2879a9f7307f410381988e5f1f9439747318f061cc2343c5110a261a1a7dbc5b7074a03441564fb58dc20ec27d9c5350d1e16aa7d8c5390b1e090c04c8f7f051e1d743a44faf9f3e1bbc36b4f3981420a3a3b6c5e50236183479c82ce833720b43b64197832e07fc0cd4fad825e126a18bc3a3062d3eae38887949f2b0e7c7ca43cf806a0f3a7d4c7851f4f20e43b24fa590661ce27d1c16303313e862eb8f4f0f793e7e33b86750a553e762c985cc83e707cc07a4f9b8cf21a8a7ccc5b70bad125e33e849709a13e5e3c687ef8fe21fba7cac22d076919ce33981ab06b93e4e1d386831f2316ec36b4f8f89da14027c6c6190d41079e2fd812f05b107960f281fd03cd3e062868f810b553e2e178811b0279094e29982529f13153c02a83e8905f1d2c388c82f0e21199e11f830104a9198e33386bd0cc53e1e378869c9f0b201c3a64f838d1a16aa1e5c3b907953e06402882d0fe9093e11f824e9eff08fc01c82549efb16342d34f7b87720f4a7bcc58f0b4d3dde06681cf03aa085a7bac797100f20844034f7383b2040c06647098f361c247b8c75104a11c16382881d0c193dbe31f816d06591ece3d9882d0f253db63d9882d0e913dae0c58185042d3da62fc868505b53d9e08e813c9ecb14f418282549ec718fc0b684be9ec304f47afc74f0e5b20343964f5d8f6620b438c4f5b8ca6195c36b48298e6e1fc44144f598cf213422d6c0a7019916a62d685030b513d5e7ab818d029d3d5e0918217030e053a7aac58d0b553d4e34183709ea3029c158829e824b053c011812302120332091c1250246085a79cc76d105a206a353c4f30b96116a352c6a50d761a9a3adc24b1e711c36386875a8f4b1f943d24f4f9072203a7a6c81b0f3f20b43d946ff8dfe1e7a3aec82d0eb920060b182168f971c143e547018e0220023d0c7010f413d2e3da88210f913d263dc87609e8f1b742eb4757905e1d5a3dcc7090f711d5641687548edf1dbc3afc8210ebd3d163f68725902a1c927a1c16702d600b27a0c16902ca00b279fc15f02ba00b279ec679036613424acc0d101ed0ece1cf83b292a3049c16c494b92a225641a28339129525664a88acb066e25624a8c343066a0d044a84f3b87fa11741ff4f39824e17c416c4f3783fe081c0f14f35840208240f14ebf9d7e0c046fc4f33880610246724251847e0942735ce6b1e663cd470382e11ce939ae73582f705be0bcc6f84f3585ca0bec6f14f339e6639ae73582eb06023782735cdfd05ce39aa799cdf31cc20bbc74f4f31869605840cb43cd87720f3267dcf311e6600bc0198cfa9e673cc4641803918d53cc60188037007a31b2797c22d0761) (q (ReplayFast.packedGroup 6 0x17e484351258c2a18747e45123846e058c7c786bd098144862b290bf083d422606c90888997058c0c941e98fde1ebc27d81e90995435611580d321aa13fa88fc0c9223b08c40f1511b80f620bc12a5119844e05f439987eb09fd445e0de868509a1445637786190cc1444e37b8660a223036c06e802ca21f1bdc8075029a0520ed2886c63d0661442e36f84d709f5442637b8f8ea20f1bb484b50a38456428a882c1590c4a12ca3a2c7530e89440e19f81570c4e0c62880c1c70392341252fd0ff14be13644c450ff89ae13744c050fd8cde1a5a87dc6250c9528560ab8159142943e6372906d844e41b287bc4db085d43d611283890dc20d041d850f3874e06c410b50f183620dd284ec075213943be13182bea18b056c86250ed8b120a1a875c1d70245426e1c7909aa04708b481150e983623f72873c2331fa1430686081bd208e0dd2800c20920020dd20e6c21d0e4e1cec0e650e582b618b40fd8779062d438e0a1814b00591d063a080f4a0bf08ac82f80f6a1c3010c06650df892212fa86ec05104c1436e03a8180a1b316641505077844241da86bc0450125435622690d38f821fb2868c2cb0ce5433e09382d4a19b05b426050cb82c6130234bc6df0d2d430e86184910d8a1342864c3c7078a133a835c1b103c13cee103815f02ba40c48358f3aa18f07d407b50c58c5a0c5a861c491099e12fc21c8f42a18310e40dd84d29eef3ddc0cc819702963cfa7bbc08501123cfc7bb5075803a053a3dfd0750f7d42fe03580f6a17b401c07b50678b6a419a85dc049019913f626e84fca173058c1f550b78e3e1e7285ac29100a21c1c3b050b3866e41ba858c7010f2942be0228f73005942b63998789076942ae0b08194a153128c3525047853e0a6c2cd9046a14f1f3c3f5508b845e422a852c73b0f19428e06980f4a1431f343f384fea13f06b40d7802ca13b055c0c047418e4a1d0284dc1b11fa542660a48194a12f08ac27f50958946111a849c6bd0d8a1a8a848c0c30b561c7c405508f8de641fa846c6370dad422e0a481dca11316e422650878bea1b5a842c5b90559420e380874aa1031a0c1ba507f8cf61a8a83ec6f31f1d41ee1048fd2a07f0e2c81f50798d9a0afa83bc4dd0dbe13ea82ac38b20a920062788800828f051c0a0802ca0eb1f3c25a507380ea03da838c149032d406680c85d4a0df08ac03a906d89fe40240c0506b819605340ef50698b6e4122833c421089941263759048a0cb1ccc391506384aa1d4c3ce506180ea03e482fcf4509fd41767d38720a0b70ec480b8180a0b33d04197505781b2113a82ac21f09ba3fa226ac68509a9414e1ef90518c5a056c25a504f82c20cb2826c0d3089e101c2eb504b876640a407a5049a05a406c2ea5047837a134a1afcfa70efe0d7c15650458c2a1a72821c201041e064a820c161065d40fe37083b2a07b06cc269503b8b6a113281cc56107f940de0d284db206b19bc26550339f0a16aa818c22f0292077a817c4310bb306f434284d28ba7176435685d2a05b087c815c6eb07650d7e359835ea0531c9c3c65027845a1bb41d990258f1a1fbc27f50238dda0eca810c72501ed407e3ff85d6a03b19e4269501b8f1e206280cd01509fd405e39b878ca02b1fbc40b50138e5203da803c7bd0e413f5e2dc82ae9f6b1f2c3cc4f918cde13227c6c20f03311a5e27d86970ffa1fa27c5cf4501ed3e0e06481de9eef00b40a181949ee7015c02c821683e71c1c3a141cd83e607327b2c1fb0d711ca639488189ea308bc8034f3b818e00b21f5c3eb09813ce606980f69e5f137427d483b825e17ec16d48398d2a14d434b41258092049241bc0491eed114e1e284528edb09143b648338a6a3e0a418c6771f2120b61d28fd6904f0e7c7da43d387720f4a1e7c3b9079d20862c88f38903b00f47b24253847e094a40ac0431ee5204e01f8f8a901b1bbc7c647f184923d42126c23f04990ed61cf83b4855b0e94156429184860a42147c243051d1f96114895887d30eec1f4431987460c62130c24104c10976120825c84bf090412f425b8482096a157c3a5055d0aae1d282aa885b0ef4216431b87460c6a1adc3a106b5095611f8254859f091416747d9873e3cba1d8c39f07610ebe1cf83ae875b0e7c1d6479187863cea246c3bf09190f9e1dd83e689130efc244448b877e122a265c4e709951136275844c8e7f1e4439f478f8f221e3a3bdc7910ef51dae3c8876a8e531e4439441fb8fe207ea39dc7f10e751f0e3f887c28f5f1fc43ec47278fe21c9a3c1c7f10f5d1cde3f88736801f1e0c00747538f061d4a38fc7830e3d1c5e3c187168e0f1f9438347e18fca1f8238ec7e50e391ffe40a88128f8320543e04767902a1d9a3b8c8270ee11f3e41387ce8f5b209c3d647fd906620c23ebc8330fad1fe641c87f88e1720e438547d590721f523e6c8390f991ef641c87bc8eff20e43bf477590721dd23fdc80d10391f7e40687de8efb20343be47dd90421f723dac8210f691c6e410871a8e8f20b43a346fd905a1bf23e3c82d0f8d1ae641d86b88ff320dc35c450d8ff614323fbc7f90a191fd63fb850c8e8f1fd428647458ffe14323a1c7fd0a1907ee3a281fa8e831d0c0fd473f8e8e07ea39cc74103f51c2e39f81fa801f1c2c00747078e0e003a381c703001d1bf637e800e89fb088427284fd0fd2) (ReplayFast.packedGroup 6 0x45c21cec6e92031047e05a8205041a047c5d48b9d03be0e745d64763898a2f7a1cec09b18a614b42c68763173e12745cc803b1ef61e4c3ce87970f3e1c7c1ce47638b1a314c2628b5b0f761edc3cf87630f9620145ef8b95232e2e4c2968f550d121a4c5cb83610729465e629852d1f8e3d541aa86890d260e545cb51958be21c2609382da823f128c62c8c1f18a6047c5e483b90e123efa08fc3b91f7e1e5c403879d0e3e1e4c3cf803b18a614b408f8c3c8e1300e42998708a32744dc85b83d2939f01542a783e6939713144e589cf07be26fa381c7cb0e0546467f6864ea31f1f3c39c518d8b1a1f243e587b50f3210bc00183d2a31710548b751898b1a13142145187a2fe12928c2c4ef09e6460e058859b087d46062f882da81af006c06640d581aa035c37e512b86c20e4a09ad12b026945fe27884ef1f5945f61b08390a10b0364842517b89e213bc26b84dd139d45e608e85e303e545de80f83b4a02b40542eb51758dd60eba80fd01f0f1545ce20080ed08fd45c6094849a9f5b0f1c7d6516f80ba0fe28b6c6f3201d45ae25a84070c9d0dd634281bd06e92dbe29b8b6ea073019c81c515f9fda192a8adc6f50cc945661a5832ea2ab42c42b74c9580aa097a5adc09b16b5321664282ef05e2320a642cc85060a32527b8c71d1ee145462aa83faa293148415050f78a6609427b0cf6104a9418e84182509eeb026c05f4f4f8a9a014412f4c6786c20b6a630c09b0b1a10b2620c54b080e014c1f34c37880e3c1261ac54d21b930c62a584070ae130a601c803318e52fb609082e7059e2fb412a47578eae1d2a142c193050a0652613cc1517813086415864a982b14fc5f2c04117c9304e29f8bf98082418a5facb6b0ea12fb60cd874897bf04845ef4beb8a7e01041284be58e123dea5efc5e9091d2f4e1d38ae993f627f41be897295cf0dfc4fe482b8f1e20aa4d6cae715d213644d64bcf8dce192c4158b898f1e0ed25bfc6e707692de61c58a2696eb06fc1c8470d8e1a1e725b8c75504bd2dbe7bd8f750b4d2dae3cd8f7a96d315545b14b67874e0ea48674b638bba16225aec015003a44fa04fcb6317822dac019809f16e214cc5e7914916ba2fac8ac8be496c72f045b58033013e2dc4299844508822d745fc8b7517da2fd42c6809b04a21d243a8874d0f3e1c741cec80707392d768af8bce9067163c4194b5b898a10ba1f4c24f01df3e142d3409f813e111462a809f16c62f045b88533179e4524220825101de1d243a8874d16fe30c461a879f0e3a201c08f439d885e030c26d8f5481df2f3c13b8c5516c62f045b8853304a203bc1ce8b5c81df2f045b18b710a6609443a587010ea21c542a5840700a615bc2e780ef00f10e763a688070ea21c743a4879f013e11045b18bc116e214cc5b78b69023f3d542c690f681df03b41d582c6813f027c5b18bc116e214cc11f8bcf22920e745b3806b04a21d243a8874b0dfe1c543cd870117be2d6c6098b7922da45ac1dd854b22c62f4c1f480790ae2088c0ac86fd01de047c090873f0fa644125b3cb6317822dc4299825116c62f045b88533179e45243a8879b16ce456c5e7409f96c62f3c5c4915b16e22f3c8a48c130a962d6c05a8bc10a660e74203805304a21d243a886ff0f3e1c541f483e722c601e4111815901a6110c6148c1518421d042c684c7013e10ba5c4cb6317822dc4299825117822dc42998bcf22921d443cd8b6796ce0f425b1cbcf04ee2f04019803900822d8c2228b5c96e32f3c13b915116e230dc5c48c2717be1e743a98f4f17812e262228b88986f2f048a8853918cd2e268a88b8918cd2f7e5e08033186d2e268a88b8917822dc4019853922de2f7c620809b22aa1d243a8874d0f3e1c74403842f018616ac26d8c60986f30dc1e85155978214e47a7c03304a12f7e8a8916f17822e2429c8b71006645545ef825101321d243a8874d0eba1c74403828f017e169c2d585b70dba3d3c416516f8b1e16345ef915518811dbe1ab876ea2db2d8c0298c12a2d72d8c2038c12986f45445e791490812101461b5169867623525e9c09901362f4c8aa8c14a2cf00d41e88fab00f145963d287428f831f043e84829905205f28b1c05300f54586290861ea26305bc8985159a2b209428afc3a707520eac16b82d50a3600741394b67880610245b3515d813202fa8adc27716c52d9e13b8b66a2b3101c3a8879b079d455e3a98250a2ab0e9c1d582a38b3602c415151538b1e1d1a8a8c279179d2dae5b58bcea29f16442164b6b84ee2daa8a6c53d05de0952417c82f04a1452e27580d903f53d7e08d82ed1ebd45261d483ab0ac2019c13950f7813643dc0615063a0c63dea852d0a50395451e04d87510e3a030a8a2c05d07f9450e0508591085d450604d80c28ef30e1450f47378ef21cdc0be46098e9e1fec304513f8222024a89ac689072d09361269135017d1dbe001800505221dbc167513d8bba0b1a407c80f0bad44ee1d383ab226544e62f882d6a26f02640614fc78b1e3f1a89ac71b0e9944ce053829a9ebf04ec7af8252a263190c1a9512f880e152c02983e8a25b00f409d912b9ebe0952246c5e90242123256ec389104d0e861d086710ff12a6656e8a9d06fe2a6256ec38307122b72894c37f02b618b41658335062e209c3ba8784a0971bac114904aa24f010438483caa10f))) (q (ReplayFast.packedGroup 6 0xbc46f4523987fe01941984e159c2a101470646ab9e861302328c4931f85193632886ab0c9948de0758216a46b0884463523382c6437a805c22702ae402a3dfc0d902b61efa8f6c34723d91efe1ef862d0f7d48c636f906ca45f48bc1a38343122548be48c834513f948b608e8f60a4570e2c4c148298c3a46ba325c8290c9548a637284fea44f008c00e80eaa017402c27c522582da0cc26e7c133071a41dc26e87eb0fd21ccc7d2817b03e246aa6dfcca51ad6101c642473d8e7a13ea652cdcf1b7e48947144c85990a3292912c2f1060a37b2911c1fd09a11efe3df844e9ff313741c58ff89b7336cc6dc84031b8948860ac921f87be189425a521d8dd213fa6dfcdcf1ae135ae6df8d6a99d307d42274a95952a33a2704c409080e382290dc0411ef548661a0833b13f1485e0b6832e8f53113c3de87a896e32dc43a45215803a024a3c1c783102d353e6af8c7f080e353a784ccf71df2101478440f1845613fc7a280f0992b153c64a4e359af60bb471a52139b8a0bb47455209825a4822908c21f0716209a3ebc7d70f0d483e01c8f7122b936f66de84071b9948366788ef5080a3c120bcc13302f132166428c9105da32f282dcf6d085d060e01e825082ff060c0f5817e9c2f07c40e549678eee473227ec6df09f9258e4b383df12c5379e112905a9ad7385c6b582f11bcd47ae05291eaa4171b948c84ca5990a32928afc3b11056193a799c60522be13fa674ccef1e66336a671cce919f2100c671520986c60b6a902c227240942ce0ab90b2a40b189c0ab86e52409481e24884a4a40b13fc3f587330eee20948e6817d05e2192a901c70f00f1480636d86050c9547fe37291f5844e13fa06bc01101ad286e8fa8a1b066a28d28fec75d051947ae0e980cc9f1301248f547a58eb21e947c451d9802647628fdcc9f1c16101470951f994860d1c51451f78062326a8f6c22523d947d619c8343141d47ce1ef84b4a3e308b48f651ef8246053a773c40708123b9a7fccff91f2e1f628f6c6ed204a1f628f5c1db029e008c06651e9a142280a8f3c56d146946468c884fea3cb098c19751e384c63cf2062c6270c9d030606280030181105e20b805d22a13eae7d583cea3c33fb427f51df83620dca8eec82510210af615e85cc944f47741c4837b144d477650f8383146d476e1c38a32a3b3006c04951d782560b628eac15920d946f602e83faa2ab45541e8482f815a0a7a381c033105d0916122870287d314e41f44bed8bd22fb2872c4e921c94186111906088a7164c2294e9584523a522d3c5350b4d43f626b90fc9ebf00f47af509d84464272860c68521813cee0ff8f3a89fb0e0c27e476d85e21db28cdc10521c1456601c8250a29700f48cd503f80763dea7f4c3a522953efe1158fe882d305a48de4f3d82c24562614c041185122b610f903e914f08dc7d1486387723efa410c2431041207611f881c8fb31bb43ec486189de3cf242fc86110be229c1be886290bf0dfc1c5885e90c32294456838510c1474e125824923a30e4c1cd81b106ed2eb62988bac851f02642c7828ea19b18fc86651cf8aa2154c36b51cd8c4e0c5a8e5c491239306cc26851c79e023bfc2628efca38b01941fc51c3840e07fc0ef51c18ab20fea8dfc061042d46f6134832e9f533ea46c782e71ad93ea617f82e91bd13a561d68fa910593a0e2a6825e9b7f3a0c17782ed1b7d3a0e6c583051d05373e6e78e95060a364a6e7c2ef05da373a417c82f00ed46ee84382da81bf13cc06f8216a37308940be51b78fba1f22826c5b501a61e343c587270f861ffc82680f6a36b170c29551b381a616d422751b1814e0a828d7c6bf0d8e1a728d6c6ef0cb946ae11081caa21708ac88551a98dca43ea8d3c4ed09de2c744df84dd164142863728227214244125cbc30505e22eca4e5cb97040a08342b291a7093a46a45c28c45023e04c40ef8565023e31440e284f109de13cc1ea8441139630f28d4c445234f2e5c6348c1f0a62449c5e24bef823a046c5f751a589e213bc8d1c5ef093546861bc81dca33f14cc08e912ca33b17c430f4f61807a3d828cdc2f904a92f265e481c71769466601180150199465e0868fe4a2e700cc87b5171820a076c85d516f8c320e6a8abc03d0275446e2a6854b172d43fe053829ea163076c1cd4ffd89e213cc8b74fcb80a2446a634c403183d3196121852d22a530466348c650d263042612c2d906ed2fd61a0817d202e0ec25a8cb5113c1047e08f8bc497af42c47e545a78d1a181a08fcc5917ae00e46298533023e06fc2d3411f97ae00e46298533023e169e7b89136823f047c2d38bd696a32d4426c8b568b4f314c2c780390a6613b42798ffd0b4e16ac2e78bf50882309412887510e3a1e6c8ae917307a13ff601c853322ae202a5fac4ed09de136c87f8a5897af047c8c28c53088200e42998bd717ea3ff280cc2c704ea0afa7fec03921ed3d56093814e975b10241e74b99845a1bb41da8f971ff1047e5d28c51023e2e6461e849f18a6317c2978c450bc6314c7aa8b970a9a2eb27aac54b175b00342c68c5897530f5458e4b9d98be1914602476381a6417a006c4c5077a2d6c3db87b90f961d0c006848e8e070ef43b181210e052e6660f811f18a614c401d8f7b0f3a1d4c62f8bc504a60bbc8c38bf2972f13c42798bd11ffa30ca5c9c4f109de) (q (ReplayFast.packedGroup 6 0x4c2635a85d6a60f0d1c7ca407f8462077a03ec6330981000603f800100f94c161fb92872607157436b5301a39e1622570ca9915c14bfe7de81dea5eb091c15f464d8ada19348765079a0f20cc2014c0290466052497a51a3895e468c25352fd80c20fe297ac1df23864bec7de52f384520eca570caef06f62b82939c2290dd649ca95dc22924e741341d947658b6e0abc3b290ed8dc64aea4e5c5b92112272c15748378b6a1b8c2b685d71022205c3e78836a07b40a407a419182c2064209ac03d026933a6123851f0a2e43b241bc7c319d1051e2b6864e8053031c0658475046613b47c7916d0d761b0c37b845f08de1114221903d00520f0c9328f3f106e01740a392fa906f0f0c06380cb24ca3cfc979883700c2051a932c51f24c9426615f82c680531af486586c3213200a28e9c9ff028328a41c48a448053474c0a08517005214a424d861f0949050606480c701963cfc0c988370282039416351d38a2a149c30f9272906f031c41b8192a1331b0c35d9099018e032c97e8207030a4bd48e98f3f078e129a97ec0c7106e4bee13f8194a5f316d496d5099841e09fc84c52f78292078297acf6b03c14bce26591c503252b9e4fd8ae714194bc630c86a4a57b1b8c95e52ef8c3246b2976c6e7204b08b481252d5a10a42244e5c7c30ed104fe4e58c52827304fc0028138906f032441b52a98dd21b7c5884b0f961e136c5814b4996922d5c26d89da857b165415e52a78a7e4b5294fc6e5253d124e31b8492a52b1b8c94a50578b72415a90bc53922b1194631b8650a38318fc90b50e9871e43a2861d0c921852a9e9538aa69e074a9c7814b1fa552487222ac4552381270e5918b1f09b2270a804c22720114bae95b8e5aa5d315442e652e789b22baa972d01707594b8e10384d0a5c31f743cb413d838a04f400580bc9713087c2eac5d52569156e37582251712206215ec55b05794b7e5148b99147d4b762ac84550b994b6e2ea902a9e1710242028f0a8bab406c2ea514f8142453a96cc05503e54b5e2998f2ca5ab14dc2988e26a5a714cc29c853f1df14b462f2860ca59f178c30652cd80a21c0a965c5390a5a387a964cd6d02ea37da963cdb302ea3a8a962cf3f0331093604c824ca58700f464352c18a72095295fc53f241d4a0e7fb8918921b243494152a98dd2405280fc6eb203e40b2948c21f2551192e19f864aa5074a4494152bda43a15b480a52bb8ada175a95cc6cd0ab205ac9434857845a089442b51f9a3f2246a8d5c1a509b246aa95bc533241d4ad637583b4a24f14fc89350c595ae0cec4b55025a04a3e524ead01b2055175637585d4934f269c86289d4a54f0f0c1e0841e921b4a44112821f1219132633781a509b61322927c6cd254d30863138c2107614786328924e9e671b9479951a98dca47848d451cd840e083c0598f3e83e347340f8835c91eb23d41c688e6a56701541304f2f8db63cba958c1ff1f1d4a7e373929ea08b034c0688a82905320a48228ff0a55f181436d822906862b7441590faa55b2aa419c8acc936b135c4da52ab9b3239841768df2a32308b427f48f38dca18948c848c1a55623044798345117923061a0834311814aae50588e7068e22e2078c34501e14aa6313833d22bd23b60218092918b23b41c4838b118923b6467838711d903c6372807520de07d407852a788aa432a952c12909494a8e41d9195094d4a866a684071aad411636386bf20894a7e36d8b0e9d6f3aac75b84031d454a767f4878ca53715641ff52998eaa30d294bc5f105b14a5637286e716152c1e26c8b06a2bf1b9c8af50f58c4a43d2949c495097d4a461168221044e242a909d2131c3d4a3e77b82ef1cf14a361c68b12a5173b647618409199d4a262a09252969f13645a752878ab20fda11cc2391f1d2c2600f801b002209a47a08068937b26f426c8b08a50b384c64f84071c3d490e7808f1f080e33b2355d2430d554a0e4aa821b136d12ae2f884aa9e073c0c2ac841e8dab1b5436386d30d7e473c92985110b994a061c3838913c527861c3838913c149fe05280a3042d49f602580cca4f704b41b182d499d318941ef8ce9096949e62ca829ea4ef0b2c8625275815a085a498c3df126149ce1e383c1094912ae2fd84aaa4e3102463c4827868e209a937c1ab1fd149b60a883308c9b4774326526b866e283a43dc87d10f614aa934c7c30f19499e1ef84ff21a6415a932c01f07f5498e046816106963f62930c2370d7e3e3a1d8c21f070e0ec28b5c0d113d9379e28d85210b99209e0ac8625044a1b9c1c588271bce1e243e7882522d5192e0ab86270c95497e1a08a0a92cf259c4b9837d13f5259e1c3837b12ed20be30f8e6a82fb0dc4417837282671b7c09984dd02f91ce64b38738a4b3496419850f5868e43d43028c208927124c25f525d840e3d6292dc3d5095d49661038376a4af01240a75255848e092c1954fed9fda193270bc6c70d7e1a820bec21b09f61fac3f487331f4a385c0be52538aa216228dac5c7236949464c2838b14d14026804817aa49f490c295524d86762872925c38d12f1492689291aea48f0d44920416b897e12ec0b583faa48b28a419d8a10a4870f1c1e184ba8bf7092c1e385fb0a55490635f86cd0b0e1992429c85110a614aa449c891112614aa445c889111614aa91fc33d018948f61818e22a477) (ReplayFast.packedGroup 6 0x2842c8888f0ec23eec1aa82db1bd20d5c7008b6b02420f343c9879f0f8e1bf421683e509192dae1e08e0b0a0e009c01d803f1a2645c46b6488f878a38642c880a1078e386c3dc887d085d220608885068a2b00cc29c80ef04a1141e293802b07820f0c28a8a95050209e4283830b11023aac721830d05b239fa440c50706160f041e18515152a09e41408527005622042028ea31c820c3416c8e7891030f041e18515152a141c18582790502149c0158cc519520c3416c8cb88a0f0f0c1e08515241a141c1e083c30a2a2a548fd8279050214e44478cdb195222049598b6b0eb1223e29c8027078200cc2028ea31c824acc3aa87492582485c8a582f31a9236cc8418ec28a0f0f041e18515152a47ec13c8ce51dca390c29f8f0507860f1477e858d07823b9401a83c71dfe471c8c68f7b0f261d543cf90dd085e141c005848e90fb131470e45158a2a21f2445c6352675220601a8041193d210e7d5807a8a3b1b1435d86608a2b0f0c1e0841f0aca177429385150a461474447846f08e61174445884311021ba498685b520294ace2a792b281eb08ac07a46cb8192111a361c6cb0d854d5e2da839ca6ab058c25e5353846e44229a8c22b01ee4d3e39287ed26194d363798500a697081c0ff81e0a68f06cc86446a781d21a9a988c2c3053d4b4e1808de8a54f460441d812d1eb142ae1a790aaa52708bc8794df19be20c043614df19be235d41758d629be30ba41818df0a46f089c1168956a4530cbc912c55d0c7e451239ec22109b21cf28b0c0af087d37962ae863322892f066f28bc0a2ab49fc91b513b9b9235b41778d8ea1230bec1798edca05b1bbc3324aa58a2245824a7c12f1ec525164a7894506760cdc5524e7d82ce2fc273ac6332525365e36686bf0cc9361e96992a71c1e14b470646178c22185c2954945928a0cd44ab494f9526253c1a08ac898b7076c92b4c5587860fbc328852a989b14c42a69154987705b41ff4c27a29e3d244104c1b90763dba606c16317e318cc25f4bd9845648a25ebc63f24492f4e2048bd717592f0673e8e10890f014c1df86ff0dfa121c8974ba18036004c89f4b81900615c25bac4511c292a6e058859b053d267628d85130b111b2e1778301060a361a361c6c305da0bfc73a46c39b5e0b9c6cb45a58c6a4c420a3c625028d0a8e1be902c817731545e086c3181a02ec5c085390d960e9c1c8839303b61a245d0803d2066094205dc3ab05462f6404c8bc1007231544ce8a9b0ea21c7405d80ed074e1b0c60686cb0a721d3440382c70b9e4d1c2d24a9b9782485c62a42a398aa2f0401c85390d9626743618c0d074e0eac1518c3b0726026c3449090933b1b0c60683a716e91b2e1d383ab0b1e16345ec82a318751b0e101820b06f21b0c0f08bd30d862e8417f8bc08d870e9c1d490cf17e2306c62d82eb06f21b2c361820304163134350869115362aa41ab837d17b2267489d81e29837309c2518c1aa6930e9c1ca53478d120e4a846c2cb1cc1199e278908c85bb421c16e41ed82da18fc1318330836f06dc24c84ce825314f433340f9808a04a2079c0f303da03e2984c6e30f121e2c41287ff2612193a39fc3a302ae1cfa9a2c2030422064a825c0d320954d0e11490bd81a642f48d9534180a214c4204916683e30e0c0f85275853602a493a533f8c6a1992856c5b70dd24054986417f82fe089485650b78aee15fc2954e7d9bca39f41768db6818342dc060533d8a6e14c429d8f2ca5eb092497a533b8b0a1bd41a68664a67302440cb53378a7203bc90b48bf844a08a445f53178dca4c5a3dfc5b90f7d16ae2c785aaa5b3090496c520197261292841c1db021a42ea5b8c5e3091d208e2999173210630c23bacb7104a107c619c82cb0c4e19c40f88823240107c63ba877f03e13e5e9868f9725694cd631984baa667186c309852aa6630eac2e486d6a65315541fb41bb83764ca2997c22f032520d641a878f07654cb631983eaa65720ac32450c5a18a2c2a994c1b7005910de21b84cc89ab06f426a467d8cfa1a0429553278ea6485a0d3c429034e137a992c6f5261d4c8e37b930ea64313ac27393208913178c27384e9091146de27384e90bc6137c8db848889bf139c27284de8207029493f8f6b020623b27dac4e709d2178c7da83d289bf1a3426f4fb59f6a1222214c4eb09ce16342145321813610aa853c1c5091646dc27047db838a1382245c4e709d2047424542918856069e3cf87da825304a4016409d8eba027414881a70df902060408fd89397163421744b5a43a429c25a473981b2272a08bc119022e046c39c531f875218d436b4e1580ce4c7a704c57b0ae614aa6f2cde5060a0bbc6c44c9d993a382470a531f8ac20fea64ecca11936100c64e531d948a27fc3028a42a1b30da486c4de59ad20bc46f2531ba10e0b5a59ccb2107be2ce22fbc5f70be61b5a2f5c5ed0bd61b5a98cc67b06ed3f5e0a2814d01c9301606c8fd6980730146018216a04b1bb481253178f1a1fbc84b53158dd640927ccc6310c5e14aa394c6eb0fca1ca47cc5313876a07d43c48733202d40a61149028a6230d3c820530f8c6619722c1c58322b53d767ba8f5d18c140a681480f6a1b718d48f150178446436a2bed017256915d62ba857ca61b1ba484b457d8afa3e7a985c6ef0d39191e37190970fd61fb441287ff0c8e)))) (q (q (ReplayFast.packedGroup 6 0x408c3c681fb02a20564194834b10a5005e444885b0442092c124823d1fe621c40d182a3003e0a2c0128017019a19a42e7835f101a349c99b8e72901b007c154884101a213941d28359101a21bc417c3150dda21d2406c4e5003e0e94125824717ae220c43a86ed2046215c3c2884711210d7e2e78017004a03341238d1d266e38fa151c88906e2007c1af82c510ea216c44682a30f0a3e9c842867188c621fa1afc24b049208f47f9801f10ea216c420904d03460344811835f0f0919a600f82a5058d0dc61258249047a3fcc438435d86f622ca11ec86910ea2254406835d10b608f445687870ffa092c1238e6b105e17fc0508f0510de22144598cd310e108f645687870ffa1e143bf85290496145c292851f049209fc1408869047a21c46698371110a1b1433486bb09b63c147e685ff0cba224a1aec895101a21d437088ab10e222d4199827f05020ebc3c2877f10d208f633886e1107a092c123823d10de2f5c42b834b1106224487a8850847b007c125823d048e09241658e471bc638c4738835d19660a2c12c9173006602743a448b5915621c444a880d10ea092c1238869105e22cc050886e91670cd484648ab84960924015480d90ea092c124880d07160dbc0d8885a905f14a41258517105d22a637c900e90af092c123834d0141215642b88a9044e2152406c80d10e921ee310926c90cb08bc97b48478c4a1fe23b7c5e90ede2fb200fc01f11122194160884690b3058c03e484f8c32198a426cd7305c637ba425c3d5088d211e4258875108208b490e87ed0dd221947cb8333108e1ffc39282470b6a3ce42eb806b0aca0a1a425c86505862232423d05d10fd0c561ac8313062a3d92422d319072120fe0699028901b0dfc438401f88ee219423a846f101a00a400f8017227e20fc119905d048e21141438333108e212c45988ab10b2034c03a8ef1221222d2425d05d10fe21d4424c2290dd632a2423c46f0a52145c292851f10f5211628b851f221e162241fd05d0496091c425884d109220fc2da8847044a213c1438ce90aca0284663833b1089213e2da8333198e15b4887884ea0f315b480f504d90b60df4438485f8dd608a482688ac904f08a495a480d90ca417423792650496091c1248827221208640ff820121a601f497a90790d8e0e444068875112a21bc4388883225221a2413c46f08ea217c125824921fe4324413931907364372413c391104d432612582470492081c1049078904f092c1238bd708de209c864910725ea45c636386a2a20f092c123820f21260cc242fd05d0a52092c28b8525048e147c1248501269a1b6435d86bf057e08241bb885f108221fc4468875257621ea87fc47508de007c00b913f06a633a2869c24b049207f410090d306ed209e29485170a4a147c43a885b112a2244428887b104e220a86ec24b04920dbc1b8820921a71b1c97a4b898b6a2e22864c24b048e092435e86bf0662429610782bea0ff08a497c505d81d2172c97a503f88c20b1a80ac4d71fed3eae23a82c69e0b136c1e04cd3837a334a77fc5c5057d3bc637390289ddf08cc0ef4eeb83620e4c0f247cd87be1ef43e6844f0d6a47ca421c843220d15d600c86190d8a15d48d64ee586e60dbc756c59921fd3aae59389c109b62c72750d225208139fe2a685330ae1399636686bf0cb9390e31885629c372ab45cc8a9c9c33006433f86831c1137a62a792d899cb088410f821d11e1334e12582490d0a0dda07cc019041e038c073819901f20652663c6eb22ed330e6618ccb080e3b1a661c4050806334a654d04d25692dae03a9028914708942be91b88ab7156c1e348a1871e41fa44fc6e92231223e2038ea0910f330c2018cc6910310142048eac90fb18d488a48798dea161432f42af8b6e0aba436c7e520ba20b242ec6f5058d210e7a287e4855f095c157466d8c6a0cba335c035108513e6336866b0fe9121611292b487c7434c27c41f387c612140f947d987120d0c3ec476184e60a1a3a2c5b924cd1a560d48f908a4f08bc0ee8523840e0652283c5870cc512361a89338885b1b8481443e587be415a1e3c6eb0bad0f1685292f28787087c0d281ca878319bc3708694814318d4195402b83620dba013cecb08063b62010c23f0a7216343a282548033028420085070a4e00841e0801907860f141e383e51102024c0138ee51dd63bbc70584c5094e06140c784bd1d4600ac17982e11d8639e490490c9110d00ae1e183c5078e228c45090c9099a0f7c10486c708b6227a013c3c7004e305470d40278142141c1e183c5004e3bf420182831e1d009e050888107ca305420080210032141c04983c31c26100c70f827d1baa009c689802b0a6e3882013c3c70782129c2838149004e4382015c3c31c26153c02a8527005600ec04d903f048a1e4c6f4875505b20c2c13043e581420f041e18ef11e02100c78f82830a0d0f3618082ff1b91028605083cd07820f141e384a703b6111a1e6c507004e0f041e2919b088d048673282ef1d75028605083c10242449c76143b79ed21332090c86d024221741c38878824302841e083c5076e04848938eea876f0f041e391271ddd048605093470242131444341218782449c77840a1804e148c1e283c71c32386c0508ddd0542135443e888681430f0c70983c71c360f1470c83c11c16149c01583b70486) (q (ReplayFast.packedGroup 6 0x14921dcd12716f90b3e79d85e118be307c3058bc4854713b42778eab234e136426b89c684c3281450384d7141904f627784f117223eb45ca8b9e8017272c0058b70823314f417792d0822f316411f85390d821b2434e8c5f07aa0eec27784f30d1a2f445d2854f093e31142f181171672312c8c28bdb0b1e3e0208bc4f109de2d0c2208c4a80130a046298bd11e5e002408b8119026200f4222813c833713c42778bfb1f5a312209ec4ad22fe2e445fc8255185e30b45f4874f0d1a1794382411998a63cbc5e88009022e04645d286c90d821a748588be5088a302a08cc3791822111408c8be5185d04661808bf9185a093c3a7874d0ff6201c30685091f65045e5e880090482314c797911b179a11145dc83b9022e2e940cd811903b62ed43488bcb1fb62ec48c28bbd0b1a1d1c3c9880510360f2c2d1856d0c0d04666298bd10012111408b8ba50d921b0408c88cf176904665e681190d921b041bc86a10279066e2f085e317262efa09ec4a5176a1b24276820d09de45fc5c98bb306e614844d691b106ae2ec208cc6890d220e6c5da411797722f347978131095a3d0c8bf87930f3a1e645d98b9103361cc43fd811b0bca204c167860d037e2f241aa91348013314c7978bc518be0ccc5c28c53223613b42788205041a138c08f81c5007204c418281df1ec20954004811b02321d243a8874f0eaa1cbc38e87fb1d06098409c813d074a034411182a3022e27448bd860e919f1a741cd48cb919e232c26b88cc98231a446084f438a6200fc7bd4f419ffa30ca79fcc0316da05d45d24c019f5a3002305c53b0c16486a625cc3d098a31125d7c15922312e5e5f982ed17892e566258305177d2e465cb8baf17220bbc5ca4b97972e2ff41768bcc9e7748042574f2f8a5e14cc5e64f05826212a2739c6191fd539c636f906e81cf038c073882e98b7049c62d46378c6e059c25e4685837a1a141ba83731536079c26a4ac19336136c56046f98df214026c2c3051b09398638c91369c9f45cc01987490ea21d2c3aa87151c8f1c0461a830b0ae138fe2b686469c631ba42eb4aa189b62a82704c491097915c62b8913100f537be6f78889002e0de481388749be30de48134def803e0a947d54dcf8a56064a669c1b319a5126624c8145094d35ce03291be9a4f08c40648d1d910a077a669c2311f0532ce1178fe303b932a670382f11bc52fb6073802c90cb06cc4324b098922497486f4aa1834a3e443eb92108c6f12ec866863705b12a7e8b283e693630474247498b80d200b245fca6d153a2a7c54687bf154122d657a8a79158e1efc57e48b39316267c4d887bf136522ae7c781ff21bd22961118075202643b23d2c7a5256515662ac93028c2f09e415f40198032185a44ac019216d224e00c93328cfb006433e41bb803206ea448c0191fad221600c909e910700647cc487f8032416243dc0191c1121c600c92c490d300648e64829803220a242bc0191611214e00c91b4908f006492448418032449241ec019222120be00c90e2901b00647e4478180323cea3a0c019215d1c0e00c8f768d5b00647f8467380323eba338c0191f3d19a600c8f408a57006479f452980323d0a016c0190059149600c852a8a3f00647ad85992665145e34685a88553144c15444ab84520ed223cc38b1e090f1e2db83c686f70de46f841478dc6051a1b8c6790d390d7e1168f9686b31bb48c84129807204a218ac533229502060af8080862708b445f430f8dda4aa2072c019054a007c072413d806e04f2154c51b09550a9e1108dce849b00e41264133871a04ca151c3a321c90a2e10d8f2e84b30cfc84e423d8dce48fa0d5c3452409005e00b8371054608f400f83a50496091c14582592126139c0d582a91082034411582a7016a0c3c43f85b921461d0439081511f4e1dfc198882d0ce60c4c437430f88c2005a153c23d002e1bc47cd80250a4a0a9c230843e855311e400bc3710546005c33482a910ea21bc187888920461e143bf911f036622148688868861f11dc33442a98cd2043412582470cd203b41518017047a092479b81e506621af436286a10946393c69f8ec3257e3802153c017047a079484a86a485470dc443a837b10d10a2e11e86f11f36221212cc4751111005e42d8259108211dc00b42598496092411e8ff310e20a2c43a8259002e0694273801f043a034411e83a5054e1c2c0fd82a30f0a1da43c0886f25e60eb433986ad061a20b2153c24b048e0aa44378bd71106056415342a982ae0a9e9a688508517005c11e828b11090a8e00f80d1074a092c123870b0f0a4bcc1d686e706660284448428b8de63e6a12cc25906fa21d212cc24b049208f47f9904d1149005e00b824b049208f47f9904d10e9005e444885b0442092c124823d1fe621c40d182a3002e092c124823d1fe621c46f18359003e091c6e982a705520964437887509ca007c1d2824b048e1bb4811878d0f0a07ec43d87f884b3007c15382a909ca0e9441740179112216c110824b049208f47f9887103460a8c00b825910ea007c81187851f4e3014338425981da13941258249047a3fcc438801f074a14a428b85250a3e0aa4153828b10de096443a86ed20460c543c681fb02ae0c3c4298e61011a0a046598e710a661c0a145c01f054e092c1238bd71106139400f83a50a52145c292851f10ea) (ReplayFast.packedGroup 6 0x165c1674c2da01247d260fc2ed1cd1304637186e51645302e32a8659059d301e64f8e1f0812382a601cbc1190a10246524531859e0ddc2988640980314c44a84bff86ce0e425fec367042d2f266a18bc91a752fa65f48cce8c8b3a6476c86451db92fee2048cb097f33c247738ce10806339a5e6ccc3179a3b025f9cd5724e235225f7c5630ce103360538ee50535029605280cc97d305d46d44be5996205d46c0469f8dde1a7a5f0c209040207825edc6c50d76197a5e8d2e7135d2f36767840919992f2e74f83051b312f262048c70978b220c1e54bbf808623b4870852b0d212ef6702840919312ee617e8e068b0b161437a8fc51116120c1394bb5910a085a5d9c1270059042608480fb042d24ee49d915c976308c40d881de974b460416b81650aa52e7e3778b9d8ce21a725cbc5b5203d08161028892972b4d4c23f491f922a244448d891d0f7e247a5c9c2d1053200b25c8ca1b13f227f419e8a0a971b235c46a833d11c52e16059802c96fb0be417e8e228aa719b419785530b112dde90b85179f0a145a5b6c0391ee22db25b8c52909792db601c8f7482d718cc0b54b658b1a4cda10ac89304292d7e2c6905a815f02bc0558570887f125c21f4b43860a3b7252bc53105b128762cb843e93ef295c5228a4f13ee1efc50e47f78cfa134a3dac3a71c320b3a286c83b0bb23eb2005c5350b1a0ef426285e30fee14343da87cb00152ce60dd843901652b1e07f821695830b3c34e9348937f44ec4d6c30513470bb47474999888221a2467c4dd09ae26fa0dac1b9036a00b245dcccf080a3b2a418c3a902c2085a409c34f10f9203e07180db08fd201611884f08d871b0c6548d668edf1f344074437892210da3a0c36110751cf627583a302b6463c829473182c60652397c53f24351cb607282be8e0b02b410b4179843e0d040bc470186a2065a36bc6330cc91b4e9648c9e849f14e412746cf81a608ac39287ff224238c2004c0091ae5156600485588a3f002428f46c980124c6a360c00923dd1a8600491548d2300249494673801249d216ec00905b918a6004933082070024081460f801246ea305c0092601181e004927e8bef00242fb45eb801217aa2f2c0092609168e004931e8ae300247b5455f8012473a298c009210d13ce00490ea89e3002487944ef80121d02276c0091ee512ce0048830890700242af43cb801219ca19fc0091eb50c560048f92861b00247ab41238012048a092c00902490b3e00486d6842f002410b42a3845e470c0ca421591061982109c009039e47ba106c0091ae60fea102c0090b2a147a0cdc347204904fe2f88c66827b120c31484b28277069439e413980663f2a09bc03b07a1047e01182a0822f004483a411591760cd445e4055808a02447aa400998a20024367821300aa045c09f8257065e14c408a4117823e045c62f82fb1789047e004805518a62e7416782a3022b0454254848100aa1b3c00486c10cbe314c09e8b9d1415045608b805518a604fc5d28115001213c427983cb023e307c2b88f43061a1e4c3aa92b3231630ca08fc05500121b3c109813f04ae0cbc24e800900aa1b043678665174a045408b8205041a13bc222844103be2e1462581c513b20cfc4d14115801208541098205041a300c00486cf0426015409b813f04ae0cbc5e2811509da2e9208ac0090d9e084c02a8137027e095c1978c53178a14cc8a582f9225a1d4408a872f234a2fbc2f8811e826f04ec09b8bc509e213bc0cd82fb05c204e45fe419b80aa314c5e2813b026e1b3c00486c10cbe14cc5fc8c2f0c8a282a09dc13700aa314c5e2853300122ffc603804124361e743a99187229a2f8209ccfad094904de5e2800905462e9409c8c07088a2ddc09b872d0e9e207209cc05505462e946298bc50a660be418a8f5f225a1d443a7811d0e5e1fec09c81c502761914307868d03350a8e5e2849f054504ee2228b8c826f002427884ef038a00dc09b813b023a30045f0413b8012046c09d82e305e2301a2b8c4a722fe2fca2b7c257050d090656084dd09ae266208fd157022a0b645f7405580aa0f542008bc5224e307a08bc009042a084c102820d180501560048215042608141068c0304f2047c6198bd1022e2f1462c8ba505f200f402a82410776002427884ef0a724b043a487510eaa1cbc959830d17e63eb4622811d1ec204ec37e81bf038a0f2c04a919b1709045e0988279023e30cc00486cf04260cbc5e284ed18be0bec29e8bf9022e307a298c009042a084c102820d18062f14276c4a30eb6307c2768bf28a130cdc56344ed8a7e0b845fc43cb842a084c102820d1e7d0ee6022814e86af0d5c3b7400984ea00245e2411f89e213cc994400980120a0462940098012047c24e82a3988a11142208c59170a30f42c692171eda2d6a08fc11f026214cc2538c1f22fe2e5c5fc411f8a1200245d284a3023e31a460f84091e822db208fc0090aca2e94251811f0a66446c28486c90d8213b410684f30a620f2c3ca87010ade173c1dc85710d460a8c88f847e8ae3076c00486d30d9208541068391232e0afc1bb82c70eb6498c62d453180122e942518c1e8a130a045e88c5307aa100413f911b0b4614c41e591270a121e743ca8b5f06161c5c380803500a215c22d1d11b17722d9429980511c9d14261e591270f264a645af44e38af2))) (q (q (ReplayFast.packedGroup 6 0x19b2440c88f1102221a6ddc1e31e6a36ea4a1d0271285446e81288bea223055c738465f9ce6197a883c929249a28da881c905067625d2754cea9116d43fe1618a9aa1eb28dc8128a64a1e73ce48b580f69d5345a446b4acba48a246a47ac631159503be2c780ee918f0c0475448c5918a23d446350eb9536111a753c8d7204a237a447cea7111e3302872c58f16dd3c261078f08a1c7080444881dea1bb158c65450d3828a073c004802ca1a3136c5a54e5d8bba0a1a729c6150c3a14925fdce5d17f6394a077c53901de09524c5cedd1dae1a3476d48bb91763b0a28bc5390a2e0942434c0b310d2262a864cea3224e37da857ce15215d417661282d8a0b7417482d451f8aaa116a108c2490a3d080e101821103312b2e362862f159542de2c793369f1b08047c650b18aaa31a214bc297057d3e2e0688f8aa15f47041fb91c50aba0cba851c5cb214530de7928c3719e1428e07482bea0270a54809509f87560caa092c5950b320cfa07dc0fb0249427615a9278a1230e248f8508d8b6a292247fc4db11fd421e3928958a0eb18cc8ad506f8b6e0e72831ca3f147a291426b92dea0bb424470082f71c452f2e5e58df2a0b737dc74c83011d75416661282da9cfb0b640f38e7ca0a74ad41da929516a93a1e08d811d1d0d39e66d98e0b05da39e2570ce891b860bb470e4597a22e165a558d02514652a6654c8ae1156141367108dc705da3a32809c0e51dfd2fbe8d78bee9e5b14f4796436986d20e4a361c31d06c6085a1bdc37b0d85077610381dca00707640e9821699131b34644450f8a1e400a804c2db1bce183a612c12b18493ff62de85629fe71b148e54ff18dee4cfa7f1c85308b53f6e7ad88929faf2ab48128a9c9f9b176441d4fcba52e17c4772c12d02563b9416b4fc9838a1a022cbd1c90729164e2c985969cff39fc29990629eb716642ca8c0a98cf3d6c51443a98752319a7c0cd550386370a7b6cf6d123139d636286bb0cb931c636686c70bfa214a5c9c3ab10fd07760ff81dc93af13d44eb410384922e4a07cc20101f1028e05181029527084463846178b96185a340c03b23250aa629082a88a1717e47c044878dc62a4a21bc681086d059e0b38e74811f022c043808f1bde00b204fc257013d0f1610e83c48487142c24341038036040a04ec24301392fd61128bf49f5b08bc97f4da585fe0c046d2437586ea3eb2719cd7905da38ca565c2c51bde2b2a2b8c0a9015a15c27d9c30105d637aa53bca7711e629f2196c32d24aa19a27d7d28d13752536194832f04960eaa43fd25510fd142628489439f5e250c19a894c9f5f0cec1a08a90984b04b410b41b9804606e46124db195462a445059291133527166d88aec934326844e24edf9f523b366d48e0105da39b2625cc4b164d2c0630e86ac9047208c66845298a5212fa565c6ad16ad271e53e89ab95962c043df8af8934326ac4e381f11341208e76f8e0310463b327d5ca2914860d0c4ff4f9f948628a419e8a109f3718cc8164f99a45e249c92f8a34958f248c53183471461043e0878ac696f328a45bc8f328ccf199c1674f419eae3d027b9ca0d1ee627f2573ca2715cd245e48b89189eaf3d5c9258a369e833d045034f9792f6291451f8ff914513dae7b58a309f27327461982ff17993e4651f8f83a04a28a27c0c36505ad10fe21f85249eef281c50591e912253d867b08918900b0e6c40283929eeb0ccc8124b7992f60e1c4ff437d86fa2de27b9c38b12e53dc68128a629edf47045164f6da04a248a48bc92906fe245a7b5d22b14c93d9637386e114d53d86494838b12093d6e522838b12f53d5e1c4838713113d0e37383ae9e8327f45068ff912e53cfe16c8845908a0e6a241ca29204e28fa04fc09f09053cee503902513f93cce51491f1147d3aae50b8a510f7e29221dec55918d100861de802097632ec41c94b21844e2462467ceab119e271c26c8b209e5f06ec2674f09840e02cc3344ef5875219a40168217025a0cc2773c8930cb9314e31d8c528f6b220c3da4ee5874e085a767c61926153b06295802d0246065274fc599053937a61dd8de89d071bd432e86d10dea197499286c50bc939a670a83f7238a443270ccbd71c2a43326ddc069110936c65928acf2522270239bc1570e6e440a6d1c29506c20eac1984b578b3a149255ed209042d2ae6371864e95271b9436d8b5694e729cc5498ab90f7e2af26b9c5410d32182a6a1c3770cfe31125a8c5410bd6187a4ebcb5109ba135c4eb4ce78d9a1afc3304ccd8cfe1a0c44a494f929e3dba661d1af079532a61d382cf137f0c544df4c898d8a32225fecbfd0ce526d626e89b4991316741d54c718256295a625cadf159e312c5564c1b98363d8a634c00907f9319e1d582ce85e337f46f082f11ac9317e00483f8983f37ec60f8da298b733c477a84091e49316637785a28c6f079c31b4509954614244aa49bf8cfe1492333c6670c761492473c62706723cca472d13b137e48ec71148b991ce22e419d88e498a70fbc2b14c51a54231e2625c1f116493126576807512a922f611388bc988b1a0c2924947928e31e261ec55907f530ce6198db5191a10146dd4c33986610242018c889867321c2038db0875718f431c852486cf0a9400f83ab05260d9c295821689a719f40dd84d28b8b0a9400f85c90b8a30be4498e648b2f) (ReplayFast.packedGroup 6 0x33e4646830519412776088870106f208d48218fbd1062132c19983bd058a11dc16084a903ce118c4728a0b117e3f5c8128a73138315b46d8464f87360e4433d930a877b128c1de8111032d0ef6251864f077919e652f89e2877b0d441de8333094615148ce861f0bda02347de839b06e62b9c23b8ecd0c790ef625183bd0c9f02340648fac877b19e411a907d0c2a18641ea8333093a128c0b7864f24c602347ef8281077a370c78d8e1d1e3e2b848cf43bd8a8a023482182351f7a132c9a2926307790ec61d88b0d169627745458b3d22ea06944ef43b1a52a15b458e89c114fe2bb458c81a50762277e10f929c93a32bf44e88a87138716dc80f43bd8bfe0b144e18fa91d9a1a6c34c83bd13be2d5456b8b0b13b64a5461049df9f523b3490982c107224c641248a9b1fc6277c5928a91968e2b6454587bf1679277e2b68b789387282c561899b15222a8c556821f0c4e15b4868915e8cf3127433c898d88821332327c23520fa185430c83d5093a128c046823502de410c7de81931062057416c864f15c2370c70e8f211d0e14e4896464f846a410c7de883109960ccc4c6864f08c60b0488d498da08608d47de883109960b144e184630582277c976898d09b22c124efcb4f13bd193e199864e917b2c1c4dd464fa68a0b147d48ecd1ae6484c5bc902523cd0c4e18988bc818b13fc47987eb0fda20943ff80c50c9e2b4c35a8e309c4b0c4c712822311e138ee35283910cf61a72712c313117a25524dec6df09fd26d64da89bc892b008c24a85288c6f433431b4dab85d625445a14c139552264426e8c12917b08ac45e4a57a2ae295a694c1d1029d346e06880d911b518f64fe91f1140d18a631e86289a3333cc65c82ef193d34566ad8d2905de344a595c4e509d213ac5954d11813e09ca286c50d094d343e7b192388cfb0b3c2b1867c97733b642a68e3a8ae315c441748c79c0639bc1708e9a85ef3a945dc82f705e638923dacdab1c060bb473746d78a66393a30bcf090cd915ee17988c6842715ec3da420b8416084a282cee523c110be0d9911c852f1bdc36b40e181c20a5a005c0e90c2d001e019802f006a34340358cfb0946346c24f8d110bc600142208d0f1a2a131424787cb0006001c68c800b0a0a1edc2174bb384962eca457cdef058a22ba446cdef058a22320f9c3bf03e51b3e2da86ce8a630e9c2984ba58be22e923b7c5b50edd2efe6f78bbe953f0eec54f47b58dea1ed26b9c69b1ae5368e1248da2842707f4109435785ce0d5a2d8c5b10b661d1a5a9c2fb1d2d278e5328a5909b6260a4eccb5313ba278c26b89d89eab0c0c7aa8e6aa31f0c0c4a88e6aa31b16d4541518b9b3207240e38d0095632ac4530518793d240944f85185910a078a8bfd1e5041e43ba8a6ca0d12e613745034ee384ea428c1634dfda13a0b3a6d7c14d028a00b25acd19924ad2d4e5ac84dd09b22d4a6cccd991d3607146954da593060e1c5184d75824e25448a682d49acf25e44c1898506be230a39bca170e6e3db250bca0f204a285a25cc4b9042d047e08f82ce825b0b6416b812d1fa515be035856e9acb098c1634bcb85760b1a348c70912a20584348419b9416244c503819b13f924ae4958a0a9773380c17d8ee286070c0c6d78bcb1772359a5e5c2f705ea35d2181cbcb1b4a37f41818d649dcb1af4772517b812241c275fc22b24693a9675f8e9a9b5f0be417982fb1b5d37e675291271bf145de35e92b0a2e7079c254516b883e11941ff516984d60cba495c36d068e24aa5a1cb43079a48f46b64b85970a282a8b2c27506613bee76b8f23060238725a1cda916863802635cc6d18d60c146404ec5a412077a550c4811541009e0138ec29c23075c0e884ec93a700e43ba49cd802a48524d2cefb267a38442978e0c931b26344d289d30f7e2732609cec51826380a8aec31f06ca0b3a6d3cda7060a3b228abc3a705a9434e6da82ed1cf5317e0688ef081bf037c62f4bbd977a37fa868c1c71b8932de2018cb69a77129469d849a9deb215c77a4faf83aa434a702c06101d5374e04a80c29a774a94257406980d200b25acd0d116b1326611084fe990700d401f8c828e1b1c3461a4363840e0d8c1984ab9a3ba2ae25c2d2811f5d04de5c28d3b1c0a374c6ff8c99186a1c3409b4d3b98523bec69d4db78eb6079c2534bed8b6e1ae2071c0e317d934ee12891270e923b1c71c929919950dd61ba883a970b342c8938d3a88af0bfc1808db687db0fb422b84511709455607180b28eeb15343ba514d8bf243c289dc669066144d698484849df74cf429e85331df5381e70391271d9144c670191271d8944a67b491c89e173c2c95a512582c612fc333c6bd0d8a1b343334fdf92a20b640ae81929f67254454981929e17406c2e94ee99ae20c0c7144137a67a04da748cfb31c4a0b9c74842eb9dd23c2c17592d29e173a3c1738e229dd33b7473682ef1c013b9636286cd0da2199a671cee505b129f60a48fde94db293c515837f14450db65368a7d068a24b216ecce31e163ba42038efa823f16641b6811f05b92c4e9568b12a243052465950bb93d2415c5154bd1a04e2f42106c45704193e165188a63067a285a382c23d12e901a6295806887570eac82045a981521c12127c5a91f0a093a852c0cb018e14aa45cc6072175223e093860e822b045445c4887a14a)) (q (ReplayFast.packedGroup 6 0x12b41e48221147e47b451442218ada43b43c1840a81bf11b423e80dd02260b0408082750002037c1a986f7264639d42f240df8d0a2f5c1fb91c50442037a06ec113058204042898711069a03741998b431e750376162847d08da023637b80dd06f64c8c04647118a260b043888714815b0c7405682168e2b00045a1819a8e230ccc23e85f5968617d2289c1130582040413a8513069a1c441998f3b11ca0c7418f821706c620ec254471182260404236868508fa0ccc47285f48d0b0b1418e86850de62012342c31d184a40241698abc8beb00041628a0b13ca27f44ff8a09122615b42db855a8a27043408982c102021c5400083530c8633ec19980ed1e761c44125927b19c6146c28985f519861a1238ac00106a6190c67d82c501da11b437b80dd0e221bdc236847d261e0232388cd6b190a32946df854b00a601e44d58b80811b02344ff413ba30e285c1d8813b0b6e1a7c2b690ed0c4e2ae234fcf711469057e2b692bd02bd1a1603f839a8c834944519438192ce0e0457445f38ef228da2f0c69d1fd62fba1b8c44706e2287434e44fd896e15742f9864087630004162892514c2299c8f68a32857b14e4819921684e725ec5208a29171228e2123c6f3047108d62ac83fc8443146c904910c840703643b741998136272a033c24700ce00b20afc983146229845cb8a4882bb0cf4515413b9f3e3e42096d027135d02b6056836b2292416207fc5f10259037661281988003044408689c10001036e15e82ce818b3d5c7b9408192f60e1c5144001821a04ec0ae80170002083c06d80dd105e03fc7fa4001822211cc09d8197046a3ee441884fd0eb60b040ae8017010220bc1018fa300020b14062815f0bc22b9c110861326a6190c00b8447076210ec44a928b119e208a110c2210a1e09ca2f0c36f153642520afc235027613f47dc8831058241f430c823502763e8c0af44fd88e604ec160819702ba08d47dc8831058a13f42f093530276065c27e82c5046a00040ae8fb910620b042f0851d0d3e2b9c86786631cd615943b69027182517868678e6b1722178227ec13b02ba08d47dc8831000213f428e83730cff079c25244fd8276065c16082351f7220c40ae868501020b1427e83730cfe04ec11a8fa3000234ea27ec22112a10ec621c844684e709cc8068286833341746f38a5682bf118c5c8819882bb04440ae814307220e9c1d8813b000208d408082171062057c1cd82c1058a11cc249844704422a6c79f43b182220ec2249ce7322290ec609d8fb885bb220464e82fb05b904ee088847702750e0650f838112f105f665693411c9904ee140815d030e00041d8849324c60d44160895102761c442508fc30d8a424c552817d15ce4a2c898914d08e6288462589a109fa2912388c15d030e0ec41a882c10926498c09d82c508e6266209dc23507220e9c08088010e2204ea0ded355219612847f5413b872206f41bc847302620b1409d800101da1c5209dc97b148628fc51e8c1102751c566c38bf317f6483c603471187220e9c5fe43b188e60ec2267d09325dd126e73992ee877b40e415f90a3250d0ec616092630666118c0cc415d800208d40278fbd032605740b083b1002e373c1de80b1088d0ef66e7819302be057482184cb1672468a1d8c4af252e111c42282c1153506665bc8a17230e1c548128a2b020b1efc516408d9402280c4fc87bf13c900060468149000206640828196833308d4000808d022205248e18198811b044408683d50119088628d85130b121d82062d0b120720a1a046c001077a08d4162846308ee3f647d182c108823ee40cb849f099e05840ae898d06f20e6c1c891af1fd619ec88a8ac119d2023436c849b22fa1fec1d88711018a409c45e822111650ec60468f9f17a20ec2388c74f0e2222d4548856d067a274441b8ad0818b03143a7c711116a1d3c548422189b20ce4562408d917e409c1108aac800302340868001138305247d649ab8a6614bc2968e2a93370ccc79d400187aa00021abce5b1dae3a247908e1d1e36163c1ab498d8d4a266c1758efb0cf23da44c6499b8d4a28348a68f211e461a3c76b498b85de3a2a3fdce891e460bbc70e400188ee0b14000835105820ef43fd9263030e262c2498999866636ac2f0498b88c60ccc3528f41131627da3fdc2c10002498c24f813106660ef411a837907360e4483e8feb0cf6445c7e1869d0db2118c5bc8715204a25e409d8a2e8edb29c45518ac31386266a1d8cacf138a2c6c591815b07611d3e7a1874b8ada4c2238aceab230d03168f880c50e2a15b44e3471595ee29ec56487bf15fd1c4659d8a8915ae1efc5a242219416270456140c5a04a22cc11080c5135629da000c001046a04448218fbd10620ccc1de871108fa18363068f3a8e230444160870100020ef411a90431f7a20c419982c50bc218368b9837a8bc328244b989ff13fa279450585b70ada087c663449b87b62662000c9dd07ae100411a81110326057426583bd02de03b414082c107360e44344835513c609248be8a9b1b9e029c67d88e5093633bc00087110e9617847148e271ae237b429a876c8bc309549608f2c893712a467d85d90936178438a8c9f1c42000429687130ff6183471147158a66094c3a8874f0e2a1fec000860d197a3d7c64849e38222410c11a8fbd10620ef48b9884493bf) (ReplayFast.packedGroup 6 0x18cc00c885b0dde15d42d182cf12e6079c4ba83a712f225dc4b3839105962f8a110c47d09ea0314110447d92f2409445a898708fa17064b9833512e916ee2dd898704b2241400085cf09ea25e44598d668b7709644828001118608ac90e87f30f1e173c27a85bb12ea25e46b3833512e516ee374847d04b2241400088c312f20314979447d8c6a0964482834f22290f9e36f83e71ce111b63f681f5204109664bc82591006260a1f3c1f520bd09661f3897104b225fc0ac897908da230c400846f12f601d480b87350e4a1f9223dc2250c4a0d1c5e7446d88fa25ec1f3897104b225fc0ac847b130e11b490f87c107c911ee37b823888db11b44be43e788de25e4400825912fe25ec16088c312f2056480b87330f12209c161898484b30f9c12c84771185119685790cc84b309640b7807508be26144be8979268621241ee90cd2205096612c89870dee0b14461822308f625ec03a846b12fa3e3c0ff807d07ba3ce439087bd20ae0b0c4b8425984b20f9e237897a84b30f9c12c88c287cf0b144c2856d12f20d1c89a425980f625e20a3c95912e101ee11180750dce0d1c989902880330f9c4bd8019130e01ec4c282c50b7e1704461897d12e2051c482807504463ce439187210e661f3c3de82592442415c4ba897f07ba43320a3c14724c2260a0a3c07b130a17044b885bf12fa0b144618019130e0f9c4bd85af0d9a1b9484b87630fd61f9c4128fa70f7a20b482b8257080e25e479e870480f700644c383e712f616bc36690ed102e1f0c0a388c308ca241403d8837236625fc1ee90ca88cb051c4618019130e16bc1f3897b21da205c39380750446229479c80d10f7d051e00c898707ce25ec2b685af000224144bc8225068e331a00cc01913064d4c0a3433181a63ce43e68720828f00644c186bf04720cc46738333028e159448285db130a16bc4618223198e25e2198c1470aca24142ed89850032260c35f85af0c3225cc4c486dd0bae08e440c88c312f21e3c1a084aa828f176c4c2801913060f9c4bd86bf0d9a051c2e1833112f9051e0a385c712fa176c4c2801913060f9c4bd86bf0d9a0cc6332833304720cc20a3c6bf0d9a216c773401987ce25ec42d84f5028e241400088c3045611944c285bf0b7617042de897d12e200644c486df0e8a30bc4bf865110f500662de85bb0d8e0064985446588ca13d40a383511209119627a8147120a16bc00088c30456365c2b28b1e87cf0f9c35f84650a02260a232c8b5130e491c1f3c90508de051e411898280f725f42e5897101a224140a3898300f608f645580f4828f172c4b885bf130a16bc3668465249e25ec4bf90ed0ada1d944088257104a051c199904112ea08f44bc407b920a25f42e5897101a216fc4c285af0d9a08ac95e897b217225fc5ec90ad0fd61f9c3f685670f9e3e9c392882d01ee095c028802f00f63cf438789750dfe0f9c82848b592f24094459c34312e522ae39287ed17b1208e4bc8803a04a20061a089728f7f25c42e5897c8f074c5c98347798dca1b7c535476f85aa0b5c01191488edb495419585f10a491d8686c8dfc8e9f27541e34715878e406c811471180020b1486246c99d4630546fb4105945628a44f48105141d1b0635f91708c7b3d14079460d892222ac7c786c524451416167831f0d9110be7788a3086f7279c507884311a90cc64bc884911850c8602b80ea84e70fcc28241e380ea3db209bcf4f19b5042e58c80d914fd03f67e7844681f70f5c02740db8642036a06ec00101f5023619980dd08ee042c07e813704623cec046834d1fa2433c17541378502042c04680010d4a0314231847301fa11dc19982c501da09d4160810102261b0402689a5088e2a6c09b827325be29143468e0682170a040858feb235a0372085c08d02160ccc0808477026208c41c984f102a20de40f18f3a81fb03f404641e380020b147b6837b1561057e03c88031861042e32780dd8502037207ec0010092032407e810b0d8104de0af8bc9241e2ef206ec2c104ea043404680dd00020d4c0a2814d08c608c423b8333058a11cc0808331088e04dc00b81e30d4a10bc7e88f3722c21bec8048dbb0a322f5c1fb41378262000409b433180020d4c0a2814d08c608c423b82c508820f6431e80170d4a3f4479b860d0df64024198463d800208c40988333026f0de4694821702a218f206ec001011a043413a82c106a60c2c08081130d82013406e86a5018a4a2c09b40dd87360e4436184470cf63fac06e4599853e0a6c2cc91de8d0b16dc32646738b320a7a31ec001076218f41bd8f6c8c1b3cdc7e886728663322419845f58bea44047c045f59b5234fc0e28ed6811b0a04046440f8d6a482a0bec5b725b5057e716817d1ca1037e6d38dfe81bb2a6c92c408d811a037c06e810d0582057c1a683330c19057e2078333058a461c34f8ab10b6e118c1628ab100020794352890d16f203140af408d81be044c1608101058a11f423685f5069a02322fac47d01be0b0419985f481bf037406f840f881e12ba289d1c31009037e23180de8443260c813897882772ec41cd40df81be03741ee8113021a0b040808275027608845d884ad9fd646b21bdc37b113e28c21bdc6eb17e908861cd83910dde19ec98785e482770de4199800102760ec48c3869f1eda3cec2db88e5063a0c7c10b83631076))))) (q (q (q (ReplayFast.packedGroup 6 0x71c6d68d090392372a408c5911f763d245ad4803838a33d20e3c803038e070c6ae48039a8a07147704801888e11748c1415f880e014c0af47e5844e2c7a184c309060e04c48d047d58ce21a8a2d5c5ab21ad03865b38c00804b009407047298a721ca235ac5950d6916ae05d85aa8b0702ec2c1442381d2108a24ac0150929082e104820a814702ec05146738ce6411a209c0470825033e14180ce8627389427a83128b7702ec2dd47cd845a13d448680011d7d1f067ca90528f7f15045d247a780923eba3d1c0bb11711cc60a487308f2b11b487c4783802e08bc8c244e38b02138a3c0c6cf058d1d968c58d991a6a070c6d0475f85260e4a3a6c4bf097a15741fd4179844a0e1c97281788e6b08bc68e41e383c63a9a395c35111d919ae7e28d970b39174602880350a6e2eb4204854d0f2631348b3866b17a61d542e882230c9630d2394c09b242e2d7c2c6811d09b60af2391d3270f751c6e1708e8e8e2f082410081de877b40e485192fd07791c164eb8b488e0305b41a946f989ba23fa2c4cc7108b5147e929851f0b1114ae24a86c50d9a167477243a78f261e743ca87550e2e391a14ccc89209d0a16487934d13b5084e5058a97067a2aa2102c00112350656112874e831308bc0a486f9050a052438086f90292083c0ca822f215606c4000818904fa1474673820506ee0afc42e8a92840b02240a481950312081467386f9041e08bc0008def0a560d9c14c8213058d08160c480011bde429429341958df20524117865b032a42ac1078fcb0df206c40008def0aee15041d382051a851be60a48351032e0224117814906a2065485586631f8a083c35c86f922b618c40008def0a560a6444946f982920d440cb8089029208bc1a881952156198c7e2820f0d721b94293800106ce0b1a372c0011bde429235cc1b10d710dbe0d88d7506dd1b4614982c68d9f0ac414346b99f960dda35ac2b525d112e625c82ce8ccf00e473f43858606282a007ca0b140e003c50140e18a4a203407042558a7200e417983850e9a0952328c66709751926100820f032918260a48781265d171e011801305261cb22e1cf0919120cba2e0c1c30031104e02e8413012516ee06e8b588b63071400c45ab822e015c008820b03aa13b21c2c0990ebe1c6c4038fc701860e142d5420d83b2083480145839f12076c0c68187117115d66798ef708123c9a2b5c9f913fe283450388d32222244a1b6c92b06da0d0c1a089348a5f19c45ab44d59b36398c1768df489633fb48ff44578c222252226c6e70c91109e22b80de884b3b140f24423877a1a9a1f5d27314010e8e13382be84cb0994163431990ae0d4a15bc2c7056e0a1a165c69d0cbe19dc33a889484bf2034163425988be460a0f9d2e11ef506868b28352823b00e48a3915880f314f417d860904a9003e48982270dca13d4321886b10ce12c4312815904b2282491791ff1eee12d48d491d511e644643f3854b0a5e178c2038053006204743de87d501aa1c3c395881b00f23d9c96784dd03e6310454f87a70f46003c3e581a11362109c81a41f38902139443385b521aa0e8421089fb09aa2814212842303e5035608e80310a961bfc3e385b10e8e31044d8842301aa113212cc2c511a6244c3c189fc8443442423f41e9870e00620dec1110119051e0f285f50031033e14082ca803300644c3897912e60d0c0de407d8506065a00cc07d130a25e400c8259120a000446180cf028e1594394897121b617020a3c0cf00fa26140f489790dd609644828001118608a400c866312e6186419a80c512ea4bcc86d878d0e4e051a067c259120a0004461801912f201f44c286eb2052033c0fa8229256a1e3439387e501e6051c3c587ff0f121ddc0f490db12ea08842b285d3198e1ad42d9831904be1d541418749242e325a110c259120a0004461801912f201f44c286eb2052033c11492b50f1a1c9c3f280f303d2198c30c916f018a32fc74e809104ee25ec71b8df30ad6274a0f4c333037b09644828001118625e403e89850442260c0de897b1092117c4be41bd844211bc4c1407d8b76096437c8904803308844c18259120a00649a9898680330964482934d131225cc00c897f0002230c9578978803315d44bd801908e2261200cc019130e15d44bd8259120a01ac00088c300fa18fc4ba85831f460ccc22e897d037a0f748d987c50f1e0faa0dec57512f600644c3807d0da218fc4ba858304b2241403584cb08ba25f42da800109d6058c45c83a30c421b8c70493551302127c8918983037a111c4c48a5f084219bc0f486b88b0709644828001118608dc4bc8983067a209c3c6878b0f86160c22e897c8b0709644828001118646cc1ee83d50d9d0fae413897880fb096448290cb07ba0004461857512f6058c1f5897d23661f143c78019130e25cc4bc8343104d00662ba897b04b224140b18001118601f400c8633265a0f744c490df12fa26042c1898523661ef43f3910b26a6260a2c1c259120a15d44bd863306a2160a2bac259120a058c0358001118625cc2ba898706a218cc453911521be260c4bc8f5714be3efa2bac259120a15d44c286f90b7708844c145758ada15d42dd89828aeb1b8c12c890500d625cc00088c3269a229c4c48333069618144ba89790c4e4cac413447d8e96209a165c2791cb9006612c8905181a) (q (ReplayFast.packedGroup 6 0xf4e21c83d308ea10c4595443988ea13942758461023212842738b33222e2b9421c84371ec62b442388b19058a23f46f785cf05222e0c62b853710c61e5c4038f79082625e440d8961008a01d47e78b608827046427584e50c3618740f8cab7167a07c459f43d389d6139c27484e5168211ac59442919706307408c84a30882127424483d308260a42244c4e709ca30fc5cd90a718710a4699087b70f962e3c148848b188d10a65e3829117750f4e6318bab0522310a0f9c6bb0921069e0d98eee82530714627411982322e0c222811918ba04a45bd8c2b1846069c2218c1682530f4c0f98c63178e01040948443187d07ce5e18c5d008207cc62b43d382320f4c0208b7283e714ec0f943d398ba14ec08c8b8b170e07ce0f984de825310a43d983d28233317462b8535023200ec7da8f7b0f321f7c26f8c470232317462b803b0a6a3dec3cc87df09be1e743a987930eba2f1c7bf812905de303c5fb883b0e820d547e38bdc8233315c62e84d50232110424481310969122626a81190882122424f8b9a896b2eec61f8b9b09be12d440e448989aa315c62e85ad187212243e487dd09be30fa2d6c441023105ee0bd895c8a6312f48bb84ba8233315c62e8bb7023230648db8c228233308c34684df0fc61f7c3f087531012207c0948833023230245ea874117cd135662e8c5709d631843db87df09be308c2758c610f6e1f7c26f87cb0912311c5e384eb18c21eec3a9881d093e2e9a148c09b09d6139c14884e709ca1f6a25ac7530fc5104e275872318c105ee03a834f20ca05ea195c2c514650ca604c809b1cad0af600082c5128a2c7c28442a1904e49a48d9429d845240f2138c0011bde022404288c2830301d411187eb0fda1ccc392818103ea0d3a06dc481099103562da90488063089c0ac86250dc6487425a906d0fd61f9c02988250f7a05643128227096a428437190fb11e62ebc83685e30ad200c406a920280b711d49a6869d07b211dc6f7916d0de6016c7c7845f03fa07fc10082710d32036c308825f1209036e13883910d32036c7e0826681b70d4c1c880db1b460b1a138cdef0d461b0433b867b0cea19c413382a1053a008c30c83530c1e09c488642679bde0b1c406901880b711bc222805a827f0ae4163405b84ce04fc02d869d07b211dc8b686f31f1e117c0fe81ff0d3237bc8b7849d0c2a182c1c88287013e38541638d65097a2034298405b8d3a0f6423b8def22da1bcc0238093139a3e3c02d844103fa21142e19296827f1a74133916d0de611dc344832b008e104c7c785ad08de117c22081ff0946024c24e89cd22de016c25e813f065224e42f98c1f09aa16346fb82bd1a650cae133869d0d320f6423b916d0de611bc8b7860b0f01099e34e83d908ee37bc8b686f31302424c35186c10cee19ec3388e9f23620a8400984a30926099c19589390ecb1d9400c498193021bcc23b82c713061b1c15f82011f1d260e37986a293030f6423b8def0de60b1c13387d491d30ea452b42f185e223a44d18dc891d30bbc6c2481191d22a74557904b1555200e647880318fd1a76379869d0cf61a948b6839086572e4c19580230c1d17266bf8da11b3a34044088d9a874717241d1421f8032087c10e88d6897335c401f8e0c817702ec25c40af817602ba4bfc0bb1c21083605d820c8b5302ec2d44651817619423b0c0bb0ec1037605d80dc8a0b02ec2824235817608d2056c0bb01591b0e05d86c281b702ec06d497d81763f6a4bdc0bb22b915c605d85708cfb02ec33e411f8176047a3d3c0bb0f4d25e605d9124911f02ec447497781764162108c0bb0421049605d812492eb02ec612497381763d6a4b8c0bb2005164e05d8592821f02ec087495981762ff24a7c0bb1ae524d605d8c68925702ec5a8490f817630f2482c0bb181523fe05d8bc48b0b02ec2c2410981760422004c0bb0011156605d85588d4302ec350460f8176183a305c0bb0c15181e05d86068bef02ec2fb45eb817617aa2f2c0bb0bc9157e05d855e89e702ec27944ef817613ba276c0bb09d912ce05d84b2879702ec1e5433f81760cfa186c0bb0619048e05d8122859f02ec16742178176085a248d0df09224b8a43cced9199e3b0c5dc8bd2902744cc875440385c20be46c98d890806362a2f9ca0b13fe282450088371405155e17d8dc881fb46c407e434f844641ca13ec5a51ff60d3c2ab85f3232a23fc13e81968aaf17cc7fd82d3102616941a780011bde186c47f855710f214942ca908104fa3ee247fc5a5069e18d4000915b1ac921e605d8557188a0cfa409c34f0c6a204c0c491150735204e40983928eeb06241c945f38c6a16941a7800110f235921bec01906fa17ca332c6c5137d103e95e856d081d14ce2998774837b02ec0de42158cca15fc10a48d5817616a476048c3817608bc5da4703846e1c0a45fc63321bd12c62b684b0865b0054168832c917b0d34232408d8176023245cc341145122d6231903e85bf0bcc16f82f51ac522ce4a4838b120d22ae45588b3151a0e2c54b48b3871a0e1c56648ab933e263c1c489a88afb088c2be901690f73b0c8938e0090bb0e945f6485b8bb64b72033c94f00cd215e51982c511ad1b5e028854d0dad04e629c81388c6f0214044802c8a7f14fc02082510ea21e6c43143758c6e0dd2411c3d508fd206e7728528838f) (ReplayFast.packedGroup 6 0xc9472e82c721de3e347cc90c8821f11cc04f410387aa027a02ac09f022200546db92a305a20d8430e810301d61a6c34c85f100aa0fbc165832501161cb202ac111049609fc16382770116023c02a85c30d5a4704474843d2345033e088841f0226040423480091876085a04fc6991d9e17c404f82d9003a475c904869b0d3236dc00a82c50002253c1a9810f0582344204fc61d013e0b2c1928327063e17c490480cf002a0b144a7810f821e0a1a067c09f0596092c951836119120b4434d8699064a0c9c18f80cf04960ea41439229025e3adc7cc8089010a10ec016412f9f56432204fc61d013e17c4125812e813f044400082c5129e16bc2f8920905760a1c191809f02123e6409542bb8d3608e42f892090bfe0ccc18e810905760e3c8ca807e85770de45bc83b10c9a1a7a15cd0a3116904fe36685db027e4102067c0cf0c15097e089810112e907064208412825f2034209412b9bee3ad475c8d330e523aba00ac01501d60e4200ac545020617c434d869906f203ac12585ff04be0074095812f05a2005435682cb0c42186415c833306a64d341ea828108c21d34487827f05863ecc10c80191e661a7c8c38ea718a2490c5e780d10382283c516873d14550ae6081825f05a204bc093836106aa03ac30c844100322e442e48eb5038a34ca00ac25f06c21514081824b002a016c220884b104614ac21188b484bf15142f8824b0576097c2f882d906c2151412582b8857717c416c83610a8a092c35682b9859611046444103820617c4075919905b205941b082c70d361a64314824b1ca62104221859c82cb040c34d824b02ca0b2c18a85bd1ca5059607581032332092c2f882d906c2110c1f9409f8d361a64125809f064a164c72941038be203ac8cc82da81d703ac2218103071e03ac7e785f105b6005400e802305ae4654953869b0d32092c21287350402114c1658505064a0afc1638e5d08e22732075c1030be20e3c16d82d7003a008c34d869902ca0c7c282876101d60ae430e8266857317c41258b0081d70aec07541658be2040c1c782d705b6059400e8023063225c420a82cb065e0ae4075cbcb08c203aa20ac103071e17c416d802305ae059418c89710536092c1f9c61d19110a6e159829a8633040c2f8838f05b6005416b8165003a008c8ca869b0d3218641258735088e151418c884b064a32244e6829b0586182c14343198be2092c165832f0d5a04fa081c61d02061bc418c88a1232a079218cc1030de2228489c81030de222848ca8be1269617c412590930faa02d430c916d12ee08bc8b4833301e30b0c45a84711f22461c7b68ea70d3e078c0788d1b085d03c68128a35033603c475341038c3217c484983f303ca1d6c8ca84a10946053484d8861063205a40f2814d21360c6479a86910d82424c13a827f0502040c00d909b058e0a54808844686331b445d9410384960c642b181030a490fce22282c70196031c849824b0886105415982b107e607543ad8127039e13bc3d38ef487e70b1c221841505621b042f8824b08520a54292916d0be210c423f86a707e61432218c24b09c6314c28644299076129a20ac2c70d8217c4125909b232a2f841d1852e88271ab416343ef854a007c40643d39fc24d2c5f082708233046442e43a782321cfa1d0c119074107ee08c81fa87070464385437582321fe2165c69b0d320b3a148c07b1461096637782ca8327470c117819303be0824138420d80a215341d3405980b2435a105c889204a21d20fcc4371dc904b651f812d09ba2912096cc67025907de30c86c70caa0b146f781f708e207e422284a706ea11d413a86c70dea0b146f7867d21ba09fc54a8a45147e28f451089ff09ae0e0c3da41f98caa25cc4be87f10ac507de25181f704fe107a0fbc5bb028a075437a900f058a012410584a3066618646f780c709de2a548e98f3283df22047c841a78a8217ac292417b83a6083208cc17b023105ae2aa816b265105ee60a8bc2823304642228c1c8253105402e88ec823304645d1817b03de07cc08c817b03de069c22f8b8309d613a409489c883df05ec62b81ef1706096409482911706218c3cc87df09ce1394270868117b907c619d8b6a83df2e0c0f793210f3e1e4c08c82910e5e10a45c741ef82320a445c184e709ca30fc5cd81c509c21f7c3cc872f177505ee27384e514b205ec27584e508c229220bdc17b09d613942318a4882f70a441e4817b08fe10c4223417b89d6139422e8a488233046484a8131023217fc27381ef0d5e139425083d302f63d8c0fc81f108a24cd49aa84bb097a1b1410384d115aa2d2c325896883e3046425083d3026205ec0fc8f6309d6139c2728ad1166622c488b843715ca104c32884e509d6046425083d3026205ec0fc84e71666445c572843711623d8c56881f707de224c72981f083ef046425083d3026205ec0fc84eb09ca2cec7b18ad108fe2bd427584e50002258419d81f7114507e627584e70a6211440f98b3515e611bc23b8b1711f607e47c7850103fe257c5f8807b166d07e635b84eb09ce07e435e86f71f862cdc452895e83e7183435e81f282f710e427581ef03ee07e4274846f08be11dc59688f9162a2bc4235850102f511ae27484eb09ce2ca488b8ae30d6e1aec37986f723922cc459789c906fe41e221cc4e709d2139459584311681))) (q (q (ReplayFast.packedGroup 6 0xd164518a30865738ec1cd42a7818a0e6c04142559bde095423f4211859e3f14108866083bb18d443f41818c26214c19f4067a382019c35541338dbe1a240b7813300ea42cc84b906103021d8c15387ed016a0ccc7cc8341145600643928a0f069e18d40fa80d1185a27a409885cb23ca098c8bf81dd22560282099c6df044e04cc19983370682283c46b8857243a1f9c7d382c113d20cac2318a2a865730143a282571edd04ce27a83451d4e089c90e87e70f7a0cac27a869f262a04cc00c86df0d1211ac51784d707f6402c507834d02550fee064813107f511ae0d98cd3223e04c41c99119205e17640fa906714550d16848885686571b7c30283450962060427a92ed06563a9a0c0c181212d0f067f99232870b186412c42f78dc220d41e042b99c3e0bfc6e24123933a4032041c27f0506020c331849d0946111415c40838836020c14183850946191424f804705ee44fa041c1230506005c0238385093e017400d8b710106128c32282f714aa249c4718a430446293217bc6a5002e052404280af14163cbc17b801914ba136c5354385888a0a0c1c2849d057336a476d8e0102563b542fa92cb0915048e20d8047088a048c22082d908c6024c224846b091209dc15c448b85f248b2244c4451a7d0ae602384450f06005c15c85710b6236a2235cee11a823b4c63087bb0ea6485c701443d8e0a233c2b689d88247172c2df8111058d02be04280ae819b005c7f280a7039e07545d9802d019a0acc09143858c8a198c1c243b79b524aac17c82e31bc50b6602e82d884ab038c12a41b7836e0eda21cc70d175902be057882e85b7008c2e382da88631c242e38bb2885f1f3467289b682571b242208445025510a60e881d7042d10960208c82807f00fc01e91f6884700a41a94417846e132a20ac5190a222d8a209c22f0292132a1fdcbb103c90fe618281c11d750d9616783650c1d0fd68c692da87e70bec38d43d78abe156420f43b181223ee21bfc20106d30b1c13c8efe86630824871432981a203dc8039088864f14e408e4321898e3fa218cc775073500ee3298593034d00d601d8035008231b218ac33512290af65ed8ece803f3e6430c86ef066645b432f8feb0aca0c541628319003e215492a89450b6e0af218ccf990c320ccc12c43159bde0962111c159044601d419842d7999a3f1215dc1fd0a4509ee165836912090956220845a849b0f7c3d4840a817f11dc162846305820a0436a8ce70c32154423182c5058217342c58281021a1ad42d781110aca000407682bb017e24a453487e514c902fe2a88463058a0b042e6858b1f3a1ad413c827b021a16bc0888565049a02fc6678cb119e2095463c40bf858a03b400380bf0ed2205c7a38a33149627cc16b826d06fe24ec842424d84f6380471086931c3902fe07680bf0a72356476d8e5f05e6093205fc0ed04a21d243a8875d0f3e1c7405f8d211a4635449668fbb228620848a7817702e249ba05fc0ed065202fa15dce4b198a34cc75c8df721ea14542d0920e84f70a0408681010aa20b1436682c10576339c2318f9d04f50aee16082c508c61b5213dd115212a144c8b7426d94c2409c51941f78196031c18c40618c7a2f6202fc06100be0ec2030c5db058617741938619088a018437a890504ea0d341a88ead1c86186c6db82bb03ed017e136827b00bd09b613f844500c2118423885dd064e176c18a8e4308860b146f7826c862b1bd416280a7019e0b0c9888321102619cc5df83150312007431985ab23450ec602f8e5c864f111422185dd0bb6151c16186f50cba4c9447a80a70ce60c9a1d4cf4513790c9e25285f71a7509b6335889280bf17742ed85df00c2111423a8471058a0b0c13b86630c32017c2c241ef93fe018e45c891a80bf37bc00d801d00c609a402f826d01ae295c4498f5112e216647a98ae7179a2b2c0f74319865a00b211ec23d146205ee373829c80c30ec4222846108e238541eb861908860fcc18c806100ca007400d82c50826190c6f7817b01ae1e9c4b891a310f21764573417b858a11c41f98413088a118470a86f5064e37bc30d86ad0c32195423a831900ca007400d801106660fd42948ca9094246045eb80d70c1205ec76f856a86330b142098e150dea190c6f783a922a20fec1fc865d0c320c64062916f10f10c6606580c706310fce23884611c2a397420b83f28827017439543b188e211841d843f3a2b6379472e43d78cb6105c72e43b18bba3a0a1d4c6c50c6608d2193c5eb0bde16fc95c43198aba0fd424a802c85b3015c22d42d79ab21454689403380664b0a15dc2c51bde0e4c33291d084bf2e3479e88c08497232c37c890109b2240a021d1d9008623b48f5881509d9070617c8556825f2214350410f98f233ac64f8cf10e5233b2084c2371061040e7c58bd8819f029c870409f80163f3c353407f815a3f2a02ac0010c320d4c02a8113020202b202ac0150002186416082c5066617fc12f91810cf643c400c8983033611cc34f8b79230e1a148ed83b0802b17c412586990d36482404f861900aa040c00a800106a60a0418e8109019e0f5c251807f07220b4441e81130d85033e20f8559019d0056081861d0d3617c412580151b6e4a8c0e0897a8207015430c809f020636dc9518361021e0aec09782ca8577043c30e85f104960702097c4010d9a) (ReplayFast.packedGroup 6 0x17741408fb9027200046f78457129e4d3404f403b85060a047dc81490272177413c81230b4a00ec363875b09460a041cd837306fa22ec4ff8a2914420d74508403b85020a0c0cb85dd024615dc32b84a3000237bc01d8446813f3f7423f809f116904e620b84a3000237bc09c857905020a0c7c685dd0826105c25081491ca63d641b48fe51001104e140841d1f71090631384128273105c0a4839b0502150420b8587233a09e47f783b10bba052409c861f092e11bc4ec86fb0e0a121c49585af13b20a042b285d7025620647c282130f1e26d43ec82408273161c140845b118e161c22d8279050610040b78cd11c7a3b8409c8e0288b70a041d88541089b187c57385ed06e510de44985932129105e140841d032d104e226882b16fd10462da8fa1207500fe01f8d68880b424c25943c38d0232aa1e0cfeb0cc10ee611591f508da30b21b7c6a90d66175a19cc97b01c10bde028853282f3063c0bc40f1809203c42dd4027804e46f494542f1873608cc13942e59e3e38749758d5485b3150c2088b688577052429342af8c3212b430c8def0afe15dc5cf428b8c32177473a8f8684e73bac0ef426f9ea205249a5426da28a3ee449a42478b5218da10ec21d196e32ea10ec40508123a0210dc78d055e1c9c85f42178c5e17f20fcc011003609bc43f415d9426057452641d590ea21bc19d8850838727f450592ed140d0626028875704b505e64e690d712fe0ee2049c09305b211fa0b6c53925ad058e5f48e9881ef3fdc34b8afb26ae2c4206dc0011271018606d892502da01842378a4080c3036c492806114a611dc22f88e10446292a06dc00111c2018452980db00524d3400c8a69043a058c53386db14661904979878d0e4e05e40fa815b01ee2864035834b021105e600088e101b64d34534816314ce1b6c014864114664bcc3c487cf00c2294c237845f1482487c5254163a6a6036e0b18a610002238451990230f1a1fbc06d8bd906a2299a06dca6102c628cc811878d0fde000447080db17b2299a06dca0914c2058c51990230f1a1c9c3c4877701b60004470806114a609f40cb8a1900d60cd45cc8d9f24ee289407981890b61058e5308a331eea0de406d83d303a9036e0a48a09146607a4136406181b6249412380610292006424f8fc3181a3d8c35e8a671432140453081f9042d018606d8925043628cc00c80db124a05e49a68a6103f22e6419982bb032e091c023806b01b624949a68a6103f22e64199800111c2223417283d921863f0c88a8a5b093a299c7fb81a502c6070c03041f9848e036c492888d09b2296c1ec81f9246505e612380db124a05e453082a7082d091e06d8925000223841238a610052006410e934d03e629a452d81a509b628cc32086e105ee0f142ff8131095d091e06d8925043600640bc824714b60a2c25781310d4a0de48d58fa50f0e408c519416381b624940b182e5098205e427a800111c22234139888d0a322e7435286d906f20f14519428b851605e430c8a67141228cc1a18b9884e73154139847e85cb18fc3198a1914ce085e5048339042d091e06d8925111a091a145c0db124a05e4446821b0032136452d8247a46610dc903863b1ca5086e0b18149045e4bec209417981b62494534817909ba135c00c83c114b505e60bc8a330c823fda0bcc1790666085a0bcc0db124a08bc39840db81b605b6519816d204a29820b6c3411411036e06d8a33221e299c2378a4100f611dc47040db803205e45348a330c82036c50c833b1ff2298410d88ad0f0e1ff43c687af0e76136c23c84c9078617fc2408f0481b705e45348019146622b43c687af02da091c53388bf01b5091e0bc8a69003228cc456878d0fde0a2c1a38a6103e63d8c5508a5a843707cc52d40db9ec6036c52d417982f2282210bcb99146505e60bc8a61003228cc1a081e91732136452d849523da299a0bcc0190436091c2378a3311c229041a081e9075a01d43c681790e4e431a0eaca3303d228220e7c2f109760bec17241099f723e34084412f915a1f5c81b40a5905a42d4156404b8096123c052837681e300040c681870f4503366f7812e809309d413f8049021a076c00b81cf03aa0dbc0668f8f11521afc163801302920d4c3348216819b0dbc0868149016a0ccc0788281021a076c00b81cf03aa0b1c06690a30996031c3d3436f850204340ed81cf03aa190c887805f069a0b1c26780cd06de2b9c2228878819b012422180a7019a0acc84e800908b6132e23f8445083d085e4488216891707b41a9446b9d8e38e436b8cca865f11ac19743f3979a327417988808427084c589833506862b6a196c451088d0a6e54d8d52826b0de48788a268237046c09a412187e60482094c5391ef1004e009848a815302a414d4041802a4672019c0410065041e08381288047008c19644c7a2de193a0bcc34102f113161248570897b295c192836485cb0b9417e8d628977372474782e305e112d603a842d03ea15f2258c62306e912563198b08892300648b785f4891f029c93e448b8046029c396448985f20bcc6d442af81a208a437592f30e9e1e142b28fa7055e0a1a235cfef0c721c221e5c6350afe0f2a215c6310ae63ff20b5c41102d500160c3818d042d000e2f18005000613142478f4b085500d601a8c29193600bc68643fb8506198a02cc18500b1)) (q (ReplayFast.packedGroup 6 0x1dc7b183d9066601fc220846308ee00040a3810f06f2010409d869b0d32179406c8f33001e101c9094077822212740464007800e04aa010c3a106ea2b7c33785d91751001e03f84450882001c1608021002e036c28e930b00a601fc231847700020b1403085090232441a029cf131e46356c3948e228043001c06d81110582044c080807f088a1104231847301da198c25182870c86051c01091c322dd008670a8cfb028e043c06c92cb12b2057c1728f0f1aae1ca470f400788e6035416080bd0aca0444321846308ca42bc185807f088a1104076810f000e008405f80d900a601dc389877d06920d643f687ff040a00041628963078e24c449740d99a9a3bf478087291c2502fe2318473079211dc00082c5126625844b5895b01b22592010c473004228a41a089fe80431114220811108e6118c23280bd0c6a495406a85650a8602fc0918169058215dc1ed84d3021e05c40bb800700fe0f2416280f7061e13fc3f587e70fda1eb43e787bd0ffe102c0ba834102fa0f1c53783df07c22a0454284d7027a3c340108e1c82fb0b14030417588c60b140ba8a7b15ee0f9457f417580fe1114220846301da05d42da87e482eb2bec57984d71e1a3d746aa40f788e6118c23280d50aca0b041e48477058a05d407b8af514f22bf406cc5b501b103de16284770792118c239846501aa15941608111088205d4222810f02e203da0baca8916762d142dc80d981b2093207bc47308c6119423b8a5108c611dc4f886eb0406292206ac0bd0c6a495422281690cc6128c1ed8d27092102f60008f9880ff035405e807f0666118c2398111000224e48fc90af186d0356239807f066602f433184a300020444231844501aa0ccc6cb8fc5003e1bbc7cd8c590bca2b2c0de806481ab1114231800101aa07946698379058203dc8138175164241bc9ab8a7482eb00041629237162243f458240f7888a07941bc846308ee00041628061146203dc112892281ef05f41fa40d58032000423b890d00fe1114220846302220b1440181c706f20b041cb85d901aa409c4da80f71b961acc0ba839d12ad03560888445100601fc23b800101aa2c3c116895481ab11140e3837908e611dc16280d5164641a453f40d5888a071c1bc80bd00fe0ccc231847308ee04440de90af0e2241a406a8a82845b05d46e541bd9a9e200c11681c51b79048e2bb8259024623fa05ec445088203b400b8f291e223564710853d16d901fe22281bd094604ac6ac8f2100fe07146e3407f85023c942228d5901da388495b8e5f08823c4404d84a3022233ec05e871d0ea20404089825300fe4132121c08d025506f60de812a847300041a9422d9e56101c78342219f3204aa03cc5e300f108567f88635002e444a0f5c2c500c200042398477042207ac0b14211858a01847b6889f0689082e03a83b883ab052400f41a78b1a152c1dd852d0e8e014c1dd879f0dfa090c34a89ca832b150c5b1418f87aa233a054c12722fa0d840eb80a9015a0b52015c02b003106062ef86fa82331ba4345868d0d1e13dc81387e70fde28ac50789e91f4e04641888c0482c71a7c7c8840f14624ad43a5869e827321346fd412585f20b846ca411f810a06140c58045031e000413b82c701d241f423f40e9800237bc07488d52145045637783c081bb0524000818b030a1e8c6f780af2129027e30c81430316442425084a304fa1d6c0c2818f000237bc00b8fc5048e00040a48def013e19e405784cc813f361c1ab407d856a047a032c0651322241c19d898e80cb01944858335121101961a08337133d005e00b809e807710a40328dae804707943b24017802e00ec7cc40178bba018432b80171bde0a043298577042a03742c3913d06d2002c1008220802f037401182830aee045403e82810582194c32b8565002e0de41cd910f13e206545184023804603762bb86530cae0a0412481250429008e27a803b0b0e01f413c86530cae0a0406e83930272028401180bf06c904e62bb85870ca6195c14081390302085209cc683034d03761418577022a01f432986570502005e00b82150b26058c09c80dd086d058e00b816315ce0b5c878416382c6128c365418183aa082a09cc0170b0e0a040b180bf06fa333419f41158ca600ec1408565022a06041608061027244547b089190e2a244209cc03b022a06042b282c100c204e448c41a7817e0cfa09cc619125208b41188463019204e41bc8fd1122d060608a858709ea11fc89e85770ca6195c140800b0b96084208ac03b022a248c887916e82731b841d9878b0ffe1d3c7a385b5125d045609c8181024a0454076837f2211060600b82810aee194c32b8214822b027c14080170aee09e42c386530cae00ec2a081810eda069c05f81148303027c13c85870cae00ec0c082390229060609282810a82154c050820721021efa09cc03b1245027e140812a80fb194c140911480770a0403e8283027217741ae80011bde00ec04f80011729027e3638541030100ee2ee803b04f20a0400081491fca027a1aec1390a82177413c8149007600047f2828124a60a0c04fcf8d213100ee1408541007604e42aa8b630506065c3298657000237bc21b403b850201f409c82810076177404f86cd222a4a2204fc139007609e40008def0502150409183ab0eb6027a091c4150cee0cfa04fc03b0506) (ReplayFast.packedGroup 6 0x33205dc5e51c0a02ea085c5dd0b9e32740858bf8819f1a6416281650bba008437880d7121e18741c880cf1529042e619810105da093a080c21d1cf639dc2038cb4819f0b146f7804304fe466c06782990371025e1628def10510236189869f1d4e3db40f182910f2a47fa017c161019a29f2010c475147e28a40108fab2049008623a808d058611841458a29021a0ccc1a68351005e0b1418983a50b9e22bc70d8b9900be23dc0858b19164e2b3c4ad842d0b721b8456e838902ae01c414e87890f1a1e143c38e950eee1f0c0fd8fa70ffa095c080908920ae067404b82ad084216441ee844708560f6401087f70d622c7441c81a91bd104362ee866308ea18648e98482805f0a2c096802f058a0d44189834d066628a41458461011a474c1d6878d021a1f0c58c8b1d159e256c8448157064104361998f82805f130c0df82c506a20c4c1a6833314520a2c230808d0586409459388f7208a2c645568acf12b61384370842d053a2b740ab87e3005e1e347f4871f012e030a075d0e9071e03ac352410583623bba081c017050d04060ab862b06ea179c18b40c991be3e1451889f118be298a05ec1010bba040c1ee80cd08ea0b140358461017a087c16282c3020a032451886e714c5041616285cf020a43cc42b92ed11c5041639087250f7a1e2c7ca90ba817b11848de855d1c2a17740818475058a01ac12f80bd1f09040613b8ea0819b04ac0808085058a37bc0448885045e052423081e1020a2e440b082c3019a40c2082c2c5020904060958f99058603b4233801f08ea0b14035888b020102f6161822b017a0dec5ec833d0fda421c4f44105855e1dd2081cde522b503b607682c5058611d4035812b06262b1c1b688c1020602f2080c3131d52441c28483a921e503b616285dd058622d4445907508ea37bc1c2806b13ee247c0828a150dc203b491880c881db142419d837a81b70ca42b78738819328c446f883f1491028e2d5814900b2028c87040c18a8a010205eca3511c6298c42189f4816708a4068821b0765023616189ea80ff05241e94079824e12f2039c51b04d6254202ac01d02ce0ff2001c3b705be367c17f82e91bc1000602a822f03fa08649a983c9000204c4026818d00fe128c3318ce70a3a159424f8143022a3034268847f088209541ee90390b4a000c33c80731ed6006403c87ab0f623e943c781cb034a2c0c4568b4c80f3112403c88f111d623dc477840d066a00bc75e8f5d1d6101e6518807908162c8a03cc6eb078a069452c4073861e13ec3f587e90fe61eb47d2878f00e601e42058c6725e626ba03cc40b119101ce039840b18ce22b48d58aea80e7102c63380bc800701540c6807f094600049a9849f08fe11242208445022a062c117807318f631bc63a8c771902000c03c407380aa063403f84a3093e00049a98445088211fc224808d0a3a07f42688115045e190c6aa818f00e601e46988d391a6e34bc2f191891e9a169a03cc643098e03146a28d3d1a16351c3468078811b14740fe84d1000204541179353049623142638d4080ff128c02a818d0a0d01561a88055091a01fc02ac05526a6000423f8441011a128c0008def0cc6150c24f80e7181a03042c4408d888a065c151808d0c320a9a02ac35100aa049c02693530002128c24f866319ce303405982550183155413640b386a2015403fc4a30a0d015602a90ab00fe45ca046c3fb032d01fe8558fca80ef0fe46cf405586a21922018c53d02d9009e0a981550e0d001e013800100aa007c003803108ee409c1bc92f103d2066a02ac031204a001e1628061004e044403f807708c611cc0188027000e11dc0888001011a0d4c2ff8055050238647348a9512b62c6c23d8b2480ff009c23984770002036c05980c10166000423b802701b611cc0038111037e3f5406484471f9e01fc0b1892302e607aa059c00108ee009c06d84630c320af484680b31245036e284887d158d00c623b8a31000200c448c40d9898e4bc2018c03113f901de30c808c8063009c0888031141e0cdc0d58a350c32090a018c2c500c2089c01380310c6a0b044f485b7163e15941a6902c80630c2c1628061044e00040768f99146a103c51484690582089c51591ff0fce1ef47d3840f10e621dc4f490bb180a00c43d24027800211dc01380db01b201dc11880c90232409a06dc4770002036a03bc02708ee000403b80db93fa28c448c8a3708e604cc0f74077800211dc013807701b3281c1a0892280ef0314813402788e6009c06280db08ee000403b80191f2e28c451b84dd01b101de003810d088e10840008477004e243406283ad0f1a1f0c23190271492422416089f0804f044c0868273021a001c2238473024611dc2418027084204c4162806108c6048c0df8101021a036c003847700023db487a821102661b740fa8151146229240bf8411100a01da013c46308e6048c00384770276447c0d9916120c614641408026827704c40008477020220140a882108247044c086811986f23f4457340f7818a06c457340db88ee3cea06cc133250503561498760818324340b140bf93aa174a05ecff715dd02ce2b287e50ab628c203fccc919820f0c63740779d2e34ac07680c11759003e40780b2800f001c140800f093611140038111011a128c09d8146801f001c088808d050211cc25184450472)))) (q (q (ReplayFast.packedGroup 6 0xae003803d00560ccc037402b88c2001c04a8a4f00ea247401c8407007a08a42008e5d04ae38540178a130056291c453885914920574812402b949e1b840e590510c5a056c3e887d30ece1dec3c782ab06360ecc456828905920de40158a6c805f00bc23a801920aa292204ac00708c200f41268a4d00de0d0c500406f88c2409423a8a48800f00f4114803900de101c82b87c50f7a1dac3c787e7180a0d6412b8e5d066612ac1d686e1000d01be2dc8461039600f411482c321e621b439282570f1639741998f95085a0eb4003c47506f200f420080d1000e299201ec461058600e451589e9025a11d4518822b00de43cc39287ed007901be096822b080e415c3de87e7007b26f401e405f825a08ac26c805f1e72101c1f1905680bf04b439287ed221600f651b8bd9049a28d2003c05f049a00f40038101224100f619981d5021900e60d185dd1e4a00f42e7858d07d217742e78039007a01bc76c8b650a7204ac17c82fb1efa202c3a98beb012a358468384a31a95025617c85dd012a11146da409583b6017c1cd406f8b1a0fa4179812a807b177401e8f170882177401e8c151df100f62ee85cf007a1104221806f0252163c40593370ea62fac6a5406fa1fe177460a8e54807b177478a85dd007a3054776403d8bba00f46e085dd0b9e11142518d5316ee3c6201ec0390bba3acc29c85cf05f200f48a583e901de1d442c58e590e3a17740538d53038a030c04a93108073060c22285dd0b9e068c0a3824b16ca3cac01c818300de140c01884a31b9a07148a087190f3e2d6c07a406f8bba173c0d1814704962d9479584710042026c01c818316da04740e481c51db237340bc849f19ee3c7403782451d26177c2ed823a8497068c0a38039030617742e7824b1e2a3c5c28b9217266e3c643a8858b0b1e128c38e8e590586370414f81c51ba5092e22081828347177470f419f801200b20c1c5dd1e4a060c60a819f01e2060c2ee84b90bba173c5b790e50b16029c6ef4183833e17747068d870346202c3a9818301e236d20d1c5dd1df2361c2e78f791efa395487f8eec833f111c23882c31536051c0cf85dd04fe173c0108c15180d067e2ee85cf1df2395485b8e0c828f09fc16185dd0b9e357c63e8d170a2a163c2c6829b1a4903d624e8f1c81a300641c3899a814b4bc4062409d8156093a01bc1c5006e44da04cc4a3028d009e2db80d1074a08ac90e935120de42b407a87e70fe601b40388fa71f6e20b42c78099004e02740528e60804f0e9c1c18c35004e1d62052c0d10346067c05241bd8b0e126a091c12305a606f2123c15108821a9a085cc490215090e5f28e4a817b024405e423b8672223a07fc01501fd077e32a827a837f177411d419380ea0f9a033c63f00cd046e2bb824a820305242ee810100be064a080c195029208bc1c981b103be0d2c2e780210dca25c430381bf02de11842228d870bbe176c06682c30486093c52b8c33193a0404176811a832b05245f0934b04e209ba0bec001032903b613f80ec81eb4d3c07a403f82fa1f3401f8246843f08cc27841178036087c887811684ab3ee40a4884484a735247058ef30cce39020dbcb7d038235b2086ccb3003d041e13f8218811b3f340db403f84520432019c425006600fa003c0070119012e003804a81d7001c07540c9800e032201dc1070075093e0038e0482f3001c0bc424d800e0aba034c10700d1024e003809280cf041c033424b820e0f2a057c107015d092608382d6848f001c2174243800e489a11ec107066108ee00383688473001c89e41f7820e07da051c0070145010e00380428463001c411413f800e04fa02cc00700b108b60038810844f001c133421f820e1c0a0dac107036908760038d648437001c86b4219820e1822108c007056d0816083913a8407001c13241fb800e40620fac10718e107ae0038ee283c7041c5cf41d3800e0c4a0e5c0071a35071e0838dae8387041c30b41bd820e427a071c10701c506ee08383ec8373001c8cc41ab820e394a0d4c007171906960038ea8833b001c75340d7800e035a0c7c10710d105fe083843e81cf041c073417d800e339207cc10701f105de083889482eb041c4494173820e06ea0b8c107112105b6083888482d3041c4414167820e21c20b2c0071181057e083884682af041c4174155820e19c20a9c1070cd10546003847e827b001c11d402d820e00b209dc00711a504e600388de8267001c45b412d800e235a092c00711c5048e08385248233001c4684115800e236a089c00711b1044600388dc821b001c466410b800e23c2083c0071bdd033e60f81250271029e0539310818f001c3c040bb800e0b1a010c0211481025e00f812a80bf11c42ee805f08c20b0c23a8445012e02ec70a80c7050e02f408340c7816a0b141998ea7230e1a7c68d823c81771774010805f01760ccc078827f1f26070a05dc5dd2126101435280210d120b146f780bb04ee3ff472940bb8bba173c1f98c9d049e2fe204bc5dd088a00843788689058a37bc2e780971fd6151c5ce80bb018e178464e8bf904ea0b7412740c78de2177404b8feb058a37bc2228547173a02ec2308e15050e160c25740bb8bba0b14021827704fe02f47fe4097812e111422180210de211841618689058a059434c85eb019e031c0ed81d903a602ec08580cd84fe) (q (ReplayFast.packedGroup 6 0x45406689a6822b00fc07c83b50f121ddc4d3856d25da0462046c445001a34fc2208edb1c023b442fa8326801b100404684a30292127c280801108be110422286bd1f8604240068ed7248638541fb8f3d0a362544748400d8d7a3f0c008805b1eae10046678ed9080e3b4476e8edb1a7e3b54765858d0a6a178c006854907ed042614080ef0212463a073ced11db61ca469f408d8802128c0a480110d4a030c22083d901ce04540628ed91dae054404682ea82730f347744077838201da097c05b0196108c1cd40cb863a0e4c1cd80bb05a2032c0728970824b0bb465c4105a4d6246207cc03f136e26ec8d489b281ef0a0400b806480a7014c79440d9802a44aa06ac0d5052a05a2069c017095102e62048e78816f39ac008409d820a030a001c0030021026e0e7801080ff07647e5407b80b60e6a038c07105c60be46f540719b220b846b7406d88b20272032c3030021007e1c49026802327f4008846f003d00460088a0b003e443c4ff8061027603641f5807102de036403689ff0022282c09d806107162654424822300ca22f407c4071803e004450586f70a0203644ff80610276007c02d893f116649ca036c01f00b601b422f8aba80db04ec0308011141627fc00f805b26a6252403f80750dd608a40699273044642f40f88abf07ba4334455401182760184114801f00b6036407b8011112e2aac2da80d300da05bc014899318ce22b480f907f02721e3405c80b70e4e1ebc3e18f392076113c8b1870f0f3e069c26d819880db04ec06c80111556034c03085b5112e226407b86430dd608a41cf91f9127a209c41f8cc7054217540bd87890f1a1e14038806d0ad2159c2cf87cf0f8640ec04d8159225e1e8427c84b10fe9004606c86430276018403d8011127e212441b8333127211944a0401181ee0364030801f0052004409d801f00b604944249273067a22aa092c12501f215b409d8229003e2a3c44e889b132a0cf4120838b115a3c2c66386010c061a343c6859f0b6607cc3a181cd156a1ee4630812e824b04ec41b847d067a2a3a008c01f01b2190c008812481f304ec559885f132d03de06c86430276018400f805b148a2aec03d8849106e25241098011157d036622f801e80230d2c11b8f63114e119460d801101f202240da883080ff443c00f40279f8a005c28e401f93fa01fc0cd801f004e03648a64027940e3dd4030813b00fe066c489886710d6281c249835f204e009c90c837915ce279431a81f923ca07dc79b401f80c204ec03f819b1226281c3748fbf173205940178333003e48644f28ae70c6a07e413180a105a603dc098814d041610c492089fe81ef281c03f89130276066c0b289e51732486431a833323ca07fc7df802f003e03dc1bc81e080ff04ec503815f1f7e2e640b2837913ca01fc01780c502aa2e4203fc33300fd057e503817d02be281426c8019133601fa0afc16d02fa1a942ff909302be282c503813b045648cc4328a032352409c5c8896723c643020b6ca0704c245346f8886482bf0d442498261229a0c644324155a126478a070c75b1cca038207fc4391bad03f607d8caf182a324a07dc0fb224e395436b8e2e81f737446ef84391bb5016e34e80bb02be016c9a6916d20fa07f40ff820101f60ac407f8983211e19dc07e40ff8c3a18641c88da312720d4c09540fb8d3a18748b683a321de055407f8845130503ae0da8376812f110c05d80eb02e6025c10481ad035e07440d9808f08a60afc08680fb02d9025e05d815f206202ec075823d0202025a0b9c0eb0d82068c845817325e202ec8b681e51e6a04c415f90ef04ae074c39b869e8347082405d80eb057e04340d781c703c903ae0758fce830741c404b417d86f2409c5034179801602ea0b9c3330576007a0b3c4a7035612dc2ca82ca80370a0483840118022006c042816682cb0a9405d4159868e056423d910522f2228a063c0151fdd001e00380c682bb001c0be415b800e091a007c007001d00060038000823f001c08f4093800e024a030c00700c10546003843c828f001c1184139800e08b2094c007044d049600385f2823b001c10e4119800e0a1208ac0070a3d04460038210821b001c1014101800e07ea07ac00703d503be003899c81db001c3e040db800e2782068c0071289033600392948193001c2e640bb800e02ea061c00702a102f6003896a814f001c4dc40a5800e255a04ac00712dd01be0038b1080bf08cc835403d86ce0e5a01cc4091db100be1bc80a480570acc8e840078b9e001c2388020800f118416180390bba1004003806b04fe11d4066827701da022404280bd007e00640158a2b13d204b451880db21e6017c2108725145e1fb40b99077203a28da015c401005643cc39087250f7a1fb43c588ad005e093442c827d13ed00be0178a4913e203241f291c114a100be3768c988057046408a81390dda1d1408891c110b204940d492ec800f118416185dd007a001c08c81150056397412b8c050ed21fbc3e183e5022204ac1ac8139114e0a5c0b2402b8666001c23a819c800f00f4161800700560ccc812847513e100ae09584610586001c4f680d3007a1774015802f1222088c1a789ef0e4a0a5c3f6835913e100be01582c3000e00f413e89e7066a2792015c2c3000e00f44fa834313c9001e01e8461000e00ac23a88431491) (ReplayFast.packedGroup 6 0x9d400780a9054a00ac200830b0502361c00980f118520e441aa8251224e03f43a491fd00d500ae005834d06960c7400783330176008c02d839b004b05c4214401d8e921d74022400b803a005c33f801d002e009413c802b00160102012c7410949002e2c08579001e049c009800b004a060c0a683932026048a012c39107360b4c01283ef210645fc35e8370808308e400e402b803a00ac007801301de1c241b0823904423e348f186cd21dd0076015800f00260a1c039801d083e3ffc02080150eb62a941318323064a216c25084bf00f245ac0c04041808219fa00ec00f0086004c00e8286808700dc01580411f3e04aa020c013023a0a1a01bc011002615d417d812a805700ac01b81e7002e129201bc2790b4a007c076812a8057003c00982870cc6007608e875a801f003c2578015003a032c6db401d8056100489384af1b6e004c01984af001e0a046c380d904a21d243ae802b080209d4035841f009e005400e8aa50a1e01042f8920906164a8c1aa82d10376015c01b80c9054a0a3407d804280af11bc0c0402b802612bc0078015003a17c401591d706a63d441cd404598b62fcc7e38bfa8057003c2578015003a0ccc0098f31005500de18f897b06ca0b3c1ca84990d0d00760078275095e036414085f106f2004c321834d0cb24a5c2858e7d003a24147818235152a449c01b80b501ea011201bc013152a094a007c4af002e0174257801700260054081800f083e00dc5528db72546098c168885b08de060425e4037895e004c0818017001e17c420f85611ffe2a9c08e8e7c801f12bc06c80130066005c6c382510ea21c74081804f032e17c4904800f1b6e4a8c13482d1005a015c8fc8df9224e367c72480371a59015e54a8b7522aa3852007c0130206013c00b81970be2003c48d8013224e015a007ca9520722dd414b8e7d001e019a035c0131a9631cc36b8d1e80bb004c08180150736044408e807e80af4b1c66d40458042044c51c904b1451010e6398ce1051e32ba015c2f10047074c04d401384fe008c095801100260bcc041840110f5009e16d80ba8027008c20d8023012204ac7cc80230b0e004c6cb884f004e09dc043804501760e6c1c985c7011e2ecc01584f28027008c04880230b0e365c427801100d604ac17982770116010c05a801101760e6c009910f03ba074c0d280d101e61c943c5902b0209010e01185870c86004409582f90802449c6818db50cce35e2011c023088a008c051827f00220154011804304fe028c0498023014609fc0088055004609fc0218283109e0c62011c27f0022008c02b803b0256128c179866300e2020a02bc02300ae0174057844680e301740a4811f0735017613f822080af008c022827700b209fc013866d00ae0524141884f0cc6027c3ad8399010a13140754057808a09dc13f8283227e01746cb8057008f0afc05d402384fe0044011827702560b8417c81c10912011c06080cf00e233fc39484411b19011e008812b091200ec4278319002204ac0e082f905c2011c5ae8ba103ba4a5c6c74055891204aa011c0550046024e14182770256004417c8b911f563a846dc40558442008e00880550912008a02ac0930632186402a4093850609dc02a861901760e4c1cd809322560284095809d065a0292049d0a30139017610d805d008a198c6cb81170c36184c7218fe70125029600884031595026e0b1806080ef38fc51a404b81ae005c05d827f06a6122c1c8862900962a9a034c14b02ae06ac1f8806880eb0524117816104e2064201ed05b002100ee20c82810506005c01d803d0da6015603b8010807b111401e8279050600ec00b809b00ca065c2a1856500c204cc491891b002201dc03a89270aee034c3a083db00a901d61158647081e0bf46b6403d850600ec00b809b00ca065c2b28441088a117c11c82a5007a246c51486d3128e01dc052403d80ca0de404d8197007a1b4c4a38077014a04b403a810e814b018416483790dd6089481580bf0f0a1e2c7d8877f0ffe090c2eb836f06c216d41ad8a22807b018448c803d026502560db812a80ab079c2fd81c30876077201ed273123900ee13c8281088a004401d804d09460a0c11c844102b6016c01e8001221e0e6c7aa403d80b608e400882211f1a3ee48388143046e042401e818e8077128c2a1849f05b205ac04a81f50aaa015402680e302ba0a040f180b70a3a085c0bb84330b3a01540a7803b0ebe02ea04ac2d909460a042a1855503c6127c0b58011014a05e200fc5870502005c673851d04f20a0c2b2811b0cda028410a85a3041e1b640088095003e43bc052d12b20b5025604a812b16fa0d04105812c812b04ac1a0810b193e0bec679401f816602f4052801f012902ce09980f712da25544998389016503de09990ad126e007c49640ed8b0e07ba06dd29f1eca1de458640cd9c1e03fc71340a780620942046ca9921ce2bb2037c061033a3db47c890f5096a064c5184069828601a2006c00d01ee0234076805b005203340088b85027215b406d80a7071a01ba076c08d001a03dc06681950d4a00fc0328333069600445c28f6b115604e42b6902511ce01ba066c1950a8a11142ff808d001a03dc24e8f311f7a0044076805b019903b68ce844c819b065c199816f21263f0c15c85f5019a0b247d440cd807e03e407687890eee))) (q (q (ReplayFast.packedGroup 6 0xebc57c8af523fe254a007c219000b0054078800b006a003c00a813104ea001401f86a50bfe1d6c18580391c3e375464f85d11c15001601a800f002a001401f92f10d4a424c0d084a10c2a1874103820f1eb220040944005807e003c3528015031a061c01a8275000a185430e8209025216a4034859b088d00fe007803c806b003c00a90a9007900ae7ab8e00801f0e6c13a83d5001e10040de83530616002c01a8d8700560f443c9875501760a9401f825d04b615340288ca0807f002c6ea403980160334651400f87aa00541cd800504122ffc00786150c3a04a2007c01507360f540028bff041246bc08040058286052c002800f007100ae0058e0a802b004400a8041007e016c978802b027a0d4c76f80bb0372010c35286c1230241ec0804041801600546b68d130b823802015c03f002a00ac1ea8f311f7a004c1c08db71fb900fe00a803d818a004a015c0150022004c3528f56802b0f5420f802b073611740de839101ae19ec92d869b002a0f5c02583ff1f7a059c422402b87aa107c13a801100560e6c02d86190d321a6c00a83d7007a04f41a98bd7007e2ffc0048790807f002c7108ae11ada344c7058fc91bb900f634c869b07ae3cc434d8619094e06ac27e8593088d00ae1ea804f083e09d41cd803d072202ec02d813d037a46bc7f5832b06a6171c1b1802b05a2067a01ec39b07aa00448218fbd072200f48be88e4807b151c98c82a9025100e620f806d088d00de0058e1e8067016c011402580160a9464f8e1f1baa3d3c3ac879b1c424b2c6b68401088a401470540139c02002e0128011001600cc0098e6b002e00da009c011004a002c00980bb0072005c01e8102806700940088033004a004c2b28287001602ec01ec11d0d9e007401dc84f1f8a474201cc00b024100de76c82f305ce399a019c00b02560bcc1708e6c804b00940788039004a03c401b8281006600440058c1521a500ce01280bb054a00dc0788275002200cc893801104ea00dc01280f101760a94019800b007900ce00980330016102417b8e32804b00dc01282750502004c01f8041224e337c009803b007e30a46c38011001608fc12891270e9201ac65a8ce1194e33742a6872919ae011466a8451009a128466c404d8f8e0efc2f48bdf18ca130c8c18cae80830a0413a8037007e0102022c7550dfe0eec64a89cf2566153c96a82cd22a5010602091271de5010689386d71c8100fe0098c5b17e600fc009853f19b500fe6c3801317e645643a4875518b600fc0098bf30a7e3bca01fc01308120594022403b807600e601c8010807700440059213017200ea01ec6d71c6500de2228025006e128c008800b1dbd00de01284a3002200e401b8275050200ee008800b24261b5c71a40398016004c0928c8a806f00942008545066600dc05d80390046186432c839301aa03d40a34039894600e201bc40106660d44083803180f600fc04d402584ea0a04012803701e200c4008800b135a004c0198c85194a37245e08c0305de35dc10683d0806f0a0401280131852029c3a8879b0062004400580131a324a3c1e78409131615d2012c011004a002c07888e4804b0044220805305de0092015c6bd0d7e171c102402580163a1468a87fb0e523a32005c00b088a009400580990056002c01d8011004a128c01b812b05f2371201bc00b004a0364015803b00260a1c08e80130016128c67d801121ee1d243ae913906aa04ac17c8d811a0a3f1c6e3402b804a002c060803b069a142c48285c501750096012800b00561104029402b80220c0476b844101cd0096012800b007609d405d802b009a049c05480e50e5a1afc73291af06560e4c0a481d70d860d4a015c0bb054a009413a800b007600c4008801300560c2c01b89df007a0c14793403d9a0e35f40c49158806f009413a80bb054a002c01b801319f600ec05387490eaa00f201bc02504ea02ec1528011060a004c67d800b0076029c3a4875519163d3c6bd402b802633ec005803b002200dc05387490eba00ac79383051a0e37341478d828057004c67d803b014e1d243aa802b007b39147a78cf280571d243aa875d0022004c182802b1b020a3c6358f4f19f900e602d82f0806f0d843b7402b860a371a012c00b0076198c0098287023a00765c8812a8017002c00e8017050200f200ec0411b6e00ac0208011004a361c13a80bb0016004c01b80f1219e25440a48c2906aa14842fc8251200200141b582bf003a385c893805480570104008802504ea002c1a992f100561d6c07086f700ae1004893803906023bda02bc33300dd00ae0058025017601041a992f103ce00446c38275054a004c019803704a217c432c86550e92475c25f807d0eaa00ac2009127008900ae008801300560ef47c94055818a00e2021c2b301590106012834b069a09d418e80111b0e02ec152800b0026010c200912700720bfc02080f1185209443a48755008b390409b8ef280870044199800b0026008c02d802b25160bfc5738f570086012479a821e8057449c8e98038804b02ec0058013050e098c00880250eb600aa01bc037224e109a021cc151b6501060098d791b6a1b5c6434039802611aa01bc013079a037c01c8cce805700dc893857b16a63b22012c0550021003e072830c8017003c005875b0cfd002e05d800b063a003c01280bb0016) (ReplayFast.packedGroup 5 0x47c002800300220074324802d000a000c03080110062004c032808103d236942ff8077025900c6012800504ee000c008801d025602540638a1a804b0074042808904ee00140188185031600940614031800a000c008801d0c92009c016c075143604aa013c39b0079000e00e8663109e09f418c80dd0026000c324802f045e3f2a00fca29147e4154522401d800a007400f85870441007e110801d02560044031801f0061007611080110cc6365c00e8027006204aa013c11d014219b408185f1004e022c0a9401d8256365c331801100620474050866d005a040c06c8059003900c60829219062900161408004803b04ac00982f5003900b644380ba8057035405d402581d202ea005c00b180d008e14a80ba8043002c6f9401d801635b200ac00b1bb1003e0058df4801300141bc8009025602ec048827701160044007884f1b2e0e4c2e381dd08de250c082400f801202440028220801b3e340cb80bb04aa0afc09f89508013001414380bb04c60024427801c8013004400280bb050e1b3c131800b072604441cd837920e20024124866300761ae43ad81e704661b4c2cb8923123224a480a89208013252c095400584fe0014006800f0012443c126805680130054004800f001a001400883330046002c6038e010466016c2228fd1144d005600a800500120044009824d028100560078011000a003400480150026016c52284f507122a64046804900bd00260048333000a003c126806f0012443c0064009801e0014199802300420034002800b04ea301c94280bb0466016c1c981b1001211542e381c7088a0bc2010c00f000a0ccc01180050022003c006800b0466016c0108353066602ec48d8a2914864c741c9847b090a06c451d878903da1dc4164812f0611003e083800d8016003c006802f1c0100360068005066600cc0058011001e00aa00ac3330045003e007849b0735003e0068005066601ec011400d8016003c0068c0700290036007801506a2003200ac00b1c0200140408010801f0d4400283330061001613f8005001e012413a80250175003e01a80051e6a0f54223845d001e107c00a8275029a05140088013006e2004058859b036600b41f8817f0a8e12840ba91c922520d4c3628d0e806f025c08086c7026900d6002800f07aa107c00a827503a2075c00481c708ba111c05580b1085202ec15f85c50e024a6a00ac00b04ea11bc1ea841f07ba003c002801103ca496c22e84470e2e0de42ff84210176025c139839303fa005415a81df06a60c2c01b8dd5193e10e47054015801602ec19981010b5e1b1c2e2837701b60b2418387730ee21fbc3e187890896)) (q (ReplayFast.packedGroup 3 0x6008801d000a00041418279032e3e3400185810b0e04ac50d8161129a0cbc01181be8007001400e80010506006c00b8011000e1a94001800101de001400e8283003609e4008801d0256286c006917d1fdd001e1cd905a80070074002800105063e3400d8279002e15fc673804700064bc4377802b0721000e002801d0002005c008831920b500060008005003a45ec1d88009012200441438007023a000c50d80211eae3f4c1c04003803a00148bd8009005e004a000c005000600740cb816500220a1c003811d021a000450d80150186055c21a8449184e003a000d0710032065c42780010016007a001c01d004a) (ReplayFast.packedGroup 0 0x3a0004014805b004d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24411 : (runProg 6 (evenMask 217) (s24411,get4 s24411 0) p24411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h96 h102 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨Z2966,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z172,(R (R Z4284 u22 22) u86 86),Z172,Z172⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5483,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,Z6730,Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z7602,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4897,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1306,(R Z5741 u96 96),Z1306,Z1306⟩,⟨(R (R Z2503 u108 108) u110 110),Z6889,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3320,(R (R (R Z7787 u44 44) u108 108) u110 110),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5083 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1506,(R (R Z6082 u44 44) u108 108),Z1506,Z1506⟩,⟨(R u84 Z2689 84),(R (R Z7077 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R (R Z5353 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z6554 u110 110),Z1871,Z1871⟩,⟨Z3018,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),(R Z4400 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R (R Z5536 u90 90) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2172 106),(R Z6761 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3226 u110 110),Z7643,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4947 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,Z5782,Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z620 15),Z5117,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6150 u44 44) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2764,(R Z7114 u110 110),Z2764,Z2764⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5379 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6618,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3068,(R (R Z7357 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4749,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5577 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2240 u108 108),Z6819,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3251 127),Z7688,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z486,(R Z4973 u90 90),Z486,Z486⟩,⟨Z1406,Z5853,Z1406,Z1406⟩,⟨(R u113 Z2569 113),(R Z6988 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3463⟩,⟨⟨Z680,Z5153,Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2841 127),Z7149,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4146 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),(R (R Z5412 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6690 u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3120 u108 108),Z7567,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4796 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1290,Z5671,Z1290,Z1290⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6846 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R (R Z7728 u110 110) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z544 79),Z5032,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,Z5971,Z1478,Z1478⟩,⟨(R u113 Z2636 113),Z7035,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨(R Z720 u110 110),Z5191,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1773,Z6404,Z1773,Z1773⟩,⟨Z2912,(R Z7215 u82 82),Z2912,Z2912⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z6495,Z1834,Z1834⟩,⟨Z2987,(R Z7248 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4298 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z5503,Z1023,Z1023⟩,⟨(R Z2104 u42 42),Z6739,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3177,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z393 88),Z4908,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1312,(R Z5746 u96 96),Z1312,Z1312⟩,⟨(R u49 Z2518 49),(R Z6899 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7794 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R Z5087 u22 22) u86 86),Z599,Z599⟩,⟨Z1513,Z6090,Z1513,Z1513⟩,⟨Z2694,Z7097,Z2694,Z2694⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z6562 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3030 63),(R Z7291 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4538 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R (R Z5541 u90 90) u96 96),Z1142,Z1142⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z6774 u44 44) u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4951 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z5823,Z1388,Z1388⟩,⟨(R u113 Z2538 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z631 15),Z5126,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6156 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7123 u44 44) u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5393 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z6668 u118 118),Z1977,Z1977⟩,⟨Z3093,Z7424,Z3093,Z3093⟩⟩,⟨⟨(R u102 Z288 102),Z4758,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1235,(R Z5605 u96 96),Z1235,Z1235⟩,⟨Z2318,(R Z6827 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3255 127),Z7696,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4978 u90 90),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1419 u20 20),Z5863,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2594,(R (R Z6996 u44 44) u108 108),Z2594,Z2594⟩,Z3488⟩,⟨⟨Z691,Z5166,Z691,Z691⟩,⟨Z1712,(R (R Z6220 u82 82) u110 110),Z1712,Z1712⟩,⟨(R u127 Z2850 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3701⟩⟩,⟨⟨⟨Z139,(R (R (R Z4258 u22 22) u86 86) u90 90),Z139,Z139⟩,⟨(R u84 Z951 84),(R (R Z5416 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2063 104),(R Z6712 u118 118),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3124,(R Z7576 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R Z4816 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,Z5704,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7740,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5047,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,Z5998,Z1482,Z1482⟩,⟨Z2658,(R Z7043 u82 82),Z2658,Z2658⟩,Z3542⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨(R u49 Z2932 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R Z5342 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1847,Z6532,Z1847,Z1847⟩,⟨Z2992,(R Z7256 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4306 u22 22) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1048 u22 22),(R Z5517 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2110 106),Z6747,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3196,(R Z7629 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4937 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1350,(R Z5751 u96 96),Z1350,Z1350⟩,⟨(R u113 Z2526 113),(R Z6911 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z612,(R (R Z5104 u90 90) u96 96),Z612,Z612⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z6104 u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7103 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z6570,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3049 127),Z7321,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4634,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z5550 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,(R (R Z6788 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3237 63),(R Z7663 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨Z1393,Z5827,Z1393,Z1393⟩,⟨(R u49 Z2544 49),Z6976,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩,⟨⟨(R u79 Z647 79),(R Z5140 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z6176 u82 82),Z1629,Z1629⟩,⟨(R u63 Z2808 63),Z7128,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5404 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2004 104),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3097 u44 44),Z7441,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4784 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,Z5628,Z1273,Z1273⟩,⟨(R Z2344 u110 110),(R Z6835 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨(R u84 Z1440 84),Z5867,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2621 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3495⟩,⟨⟨Z703,Z5179,Z703,Z703⟩,⟨(R Z1736 u42 42),(R (R Z6276 u44 44) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2870,(R Z7173 u82 82),Z2870,Z2870⟩,Z3721⟩⟩,⟨⟨⟨Z152,(R (R Z4266 u22 22) u86 86),Z152,Z152⟩,⟨Z961,(R Z5427 u90 90),Z961,Z961⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6720,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3128 63),Z7585,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4855 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1298,(R Z5726 u96 96),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R (R Z7759 u44 44) u108 108) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z573,(R (R Z5073 u22 22) u86 86),Z573,Z573⟩,⟨Z1495,Z6018,Z1495,Z1495⟩,⟨(R Z2671 u20 20),(R Z7050 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3566⟩,⟨⟨(R u15 Z731 15),(R (R Z5323 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1801,(R (R Z6430 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u113 Z2947 113),(R Z7226 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z5349 u22 22) u86 86),Z758,Z758⟩,⟨(R u104 Z1856 104),Z6547,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u106 Z3003 106),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4383 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1069,(R Z5522 u90 90),Z1069,Z1069⟩,⟨(R u106 Z2116 106),(R Z6753 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3210,(R (R Z7638 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z5764,Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,Z7816,Z3372,Z3372⟩⟩,⟨⟨(R Z616 u108 108),(R Z5110 u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6132,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),Z7107,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z793 79),(R (R Z5374 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1906 102),Z6607,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3057 127),Z7343,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z258,(R Z4737 u90 90),Z258,Z258⟩,⟨(R u88 Z1162 88),(R Z5563 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,(R (R Z6813 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u63 Z3247 63),(R (R (R Z7680 u44 44) u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4966 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1398,Z5831,Z1398,Z1398⟩,⟨(R u49 Z2548 49),Z6981,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨(R u79 Z658 79),(R Z5145 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7140 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R (R Z5408 u22 22) u86 86),Z934,Z934⟩,⟨Z2016,(R (R (R Z6684 u44 44) u108 108) u118 118),Z2016,Z2016⟩,⟨Z3110,Z7465,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4789 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),Z5648,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,Z6842,Z2352,Z2352⟩,⟨Z3264,(R (R Z7724 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z519 15),(R Z5010 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z5871,Z1465,Z1465⟩,⟨(R u113 Z2632 113),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3505⟩,⟨⟨Z711,Z5185,Z711,Z711⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6330 u44 44) u108 108),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7190 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3739⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5460 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6726 u44 44) u108 108),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3153 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4877,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1302,(R Z5730 u96 96),Z1302,Z1302⟩,⟨(R (R Z2476 u40 40) u44 44),Z6882,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3298 127),(R Z7766 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z586,(R (R (R Z5077 u22 22) u86 86) u96 96),Z586,Z586⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨(R u84 Z2683 84),Z7058,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3578⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,(R Z6442 u118 118),Z1813,Z1813⟩,⟨(R u113 Z2956 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,(R (R Z6474 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2976,(R (R Z7244 u82 82) u110 110),Z2976,Z2976⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4290 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5484,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2095,(R Z6731 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3165 127),Z7604,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,Z4900,Z390,Z390⟩,⟨Z1307,(R Z5743 u96 96),Z1307,Z1307⟩,⟨(R u49 Z2510 49),Z6891,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,(R (R Z7788 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5084 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1507,(R (R Z6083 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2690,Z7079,Z2690,Z2690⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R (R Z5355 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R Z6555 u110 110),Z1885,Z1885⟩,⟨(R u63 Z3019 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4404 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R (R Z5538 u90 90) u96 96),Z1075,Z1075⟩,⟨(R u106 Z2182 106),(R (R Z6762 u82 82) u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7647 u44 44) u108 108),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4948 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5783,Z1381,Z1381⟩,⟨(R u113 Z2535 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3394,(R (R (R Z7845 u44 44) u108 108) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z621 15),Z5122,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6151 u44 44) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2774 u38 38),(R Z7116 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5380 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6623 u118 118),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3071,(R (R Z7365 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4752 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5581 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2295,Z6820,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4975 u90 90),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1407,Z5856,Z1407,Z1407⟩,⟨(R u113 Z2570 113),Z6989,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3464⟩,⟨⟨Z688,Z5154,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z948 84),(R (R Z5413 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6695 u110 110) u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z3121 u108 108),Z7570,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4797 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z5681,Z1291,Z1291⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7729 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z545 79),Z5033,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,Z5990,Z1479,Z1479⟩,⟨Z2645,(R Z7040 u82 82),Z2645,Z2645⟩,Z3525⟩,⟨⟨(R Z721 u110 110),Z5192,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨(R u49 Z2920 49),(R Z7216 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6496,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2989 u42 42),(R (R (R Z7252 u44 44) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4300 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1038,Z5504,Z1038,Z1038⟩,⟨(R Z2105 u42 42),(R (R Z6743 u44 44) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3182,(R (R Z7624 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u104 Z394 104),(R Z4910 u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,(R Z5747 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2522 49),(R Z6906 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,Z7795,Z3327,Z3327⟩⟩,⟨⟨Z602,(R Z5091 u96 96),Z602,Z602⟩,⟨Z1516,(R Z6095 u118 118),Z1516,Z1516⟩,⟨Z2700,Z7098,Z2700,Z2700⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R Z6563 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3031 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4542 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R Z5543 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6781,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3233 63),(R (R Z7655 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4952 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5824,Z1389,Z1389⟩,⟨(R u113 Z2540 113),Z6971,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R (R Z7849 u110 110) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z634 15),Z5128,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7124 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5394 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1998 u40 40),Z6672,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3094 u44 44),(R (R Z7429 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z291 102),Z4763,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1236,(R Z5606 u96 96),Z1236,Z1236⟩,⟨Z2319,Z6829,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4980 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z1428 84),Z5864,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2597 49),Z6998,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨Z694,Z5167,Z694,Z694⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6228 u82 82) u118 118),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2852 127),(R (R Z7168 u110 110) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩⟩,⟨⟨⟨Z141,(R (R (R Z4259 u22 22) u86 86) u90 90),Z141,Z141⟩,⟨(R u84 Z952 84),(R (R Z5417 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2064 104),Z6713,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3125 63),Z7577,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z349,(R Z4822 u90 90),Z349,Z349⟩,⟨Z1295,(R Z5712 u96 96),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6858 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7743 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5051,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z6010 u44 44) u108 108),Z1490,Z1490⟩,⟨Z2659,(R Z7044 u82 82),Z2659,Z2659⟩,Z3543⟩,⟨⟨(R u15 Z727 15),(R (R Z5317 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1796,Z6414,Z1796,Z1796⟩,⟨(R u113 Z2940 113),(R (R Z7223 u82 82) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z5344 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1848,Z6534,Z1848,Z1848⟩,⟨(R u106 Z2994 106),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z189,(R (R Z4308 u22 22) u86 86),Z189,Z189⟩,⟨Z1063,(R Z5518 u90 90),Z1063,Z1063⟩,⟨(R u106 Z2112 106),(R Z6749 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3197,(R Z7630 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1355,(R Z5752 u96 96),Z1355,Z1355⟩,⟨(R u113 Z2527 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R (R Z7811 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z613 u108 108),(R Z5105 u90 90),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6112,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2738 113),Z7104,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),(R (R Z6584 u44 44) u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3050 127),Z7322,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z4638,Z244,Z244⟩,⟨(R u88 Z1158 88),(R Z5560 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2212 u44 44),Z6807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3238 63),Z7664,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z471,Z4962,Z471,Z471⟩,⟨Z1394,Z5828,Z1394,Z1394⟩,⟨(R u49 Z2545 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R Z5142 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R Z6184 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2811 63),(R (R Z7132 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z888 u20 20),(R (R Z5405 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2006 104),(R (R Z6680 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3099,(R (R Z7448 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5640,Z1274,Z1274⟩,⟨(R Z2345 u110 110),Z6836,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3260 127),(R Z7708 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5004 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5868,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2622 113),Z7013,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3496⟩,⟨⟨Z705,Z5180,Z705,Z705⟩,⟨(R (R Z1737 u38 38) u42 42),Z6310,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7177 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3724⟩⟩,⟨⟨⟨Z154,(R (R (R Z4269 u22 22) u86 86) u96 96),Z154,Z154⟩,⟨Z969,(R Z5428 u90 90),Z969,Z969⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6721,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3140 63),(R Z7586 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4857 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1299,(R Z5727 u96 96),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6877 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z576,(R (R (R Z5074 u22 22) u86 86) u90 90),Z576,Z576⟩,⟨Z1496,(R Z6035 u82 82),Z1496,Z1496⟩,⟨Z2678,(R (R Z7051 u82 82) u118 118),Z2678,Z2678⟩,Z3569⟩,⟨⟨(R u15 Z732 15),(R (R Z5324 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R (R Z6432 u44 44) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2952 113),(R Z7227 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z5350 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1857 104),(R (R Z6550 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u106 Z3005 106),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4389 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z5531 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R Z6754 u82 82),Z2135,Z2135⟩,⟨Z3216,(R Z7639 u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4942 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,Z5775,Z1367,Z1367⟩,⟨(R u113 Z2531 113),(R Z6916 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R (R (R Z7833 u44 44) u108 108) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R Z617 u108 108),(R Z5111 u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6139,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2745 113),Z7110,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u96 96),(R (R Z5376 u22 22) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u102 Z1907 102),(R (R Z6610 u44 44) u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z3061 127),(R (R Z7348 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4738,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1165 88),(R Z5565 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2236 u108 108),Z6815,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4968 u90 90) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1400,Z5832,Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6982,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3456⟩,⟨⟨(R u79 Z659 79),(R Z5146 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6203 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),Z7142,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4126 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z938 u20 20),(R (R Z5409 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,(R (R Z6686 u44 44) u108 108),Z2029,Z2029⟩,⟨Z3112,(R (R (R Z7479 u44 44) u108 108) u110 110),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4791 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z5652,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,(R (R Z6843 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R (R Z7725 u44 44) u108 108) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5017,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5915,Z1469,Z1469⟩,⟨(R u113 Z2633 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3506⟩,⟨⟨Z714,Z5187,Z714,Z714⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6332 u44 44) u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7192 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3742⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4274 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5461 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2073 104),(R Z6727 u110 110),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3154 127),Z7594,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4878,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1303,(R Z5731 u96 96),Z1303,Z1303⟩,⟨(R Z2477 u44 44),(R Z6884 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3316 u96 96),Z7767,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5078 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1501,Z6063,Z1501,Z1501⟩,⟨Z2684,(R (R Z7063 u44 44) u108 108),Z2684,Z2684⟩,Z3579⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z6444 u118 118),Z1814,Z1814⟩,⟨(R u113 Z2958 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,(R (R Z6476 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2978,(R Z7245 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4294 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),Z5487,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2096,Z6735,Z2096,Z2096⟩,⟨(R u127 Z3166 127),(R (R Z7607 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4905 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1308,(R Z5744 u96 96),Z1308,Z1308⟩,⟨(R u49 Z2514 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z593,(R (R Z5085 u22 22) u86 86),Z593,Z593⟩,⟨Z1510,(R (R Z6084 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u84 Z2691 84),Z7095,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R (R Z5360 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R Z6556 u110 110),Z1886,Z1886⟩,⟨(R u63 Z3024 63),(R (R Z7289 u82 82) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4470 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5539 u90 90) u96 96),Z1129,Z1129⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6763 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7648 u110 110),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4949 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5784,Z1382,Z1382⟩,⟨(R u113 Z2536 113),Z6943,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,(R (R (R Z7846 u44 44) u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z5124,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6152 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2775 u22 22),Z7117,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5381 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6656 u44 44) u108 108),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3086,(R (R Z7391 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4754 u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5603 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2300,(R (R Z6824 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7693 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4976 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1410,Z5857,Z1410,Z1410⟩,⟨(R u113 Z2575 113),(R Z6990 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨Z689,Z5155,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),(R (R Z7164 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4254 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z949 84),(R (R Z5414 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2061 104),(R Z6700 u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3122 u108 108),(R (R Z7573 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4813 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,Z5683,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6851 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7736 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5043,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5992,Z1480,Z1480⟩,⟨Z2647,(R Z7041 u82 82),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5313 u22 22) u86 86) u90 90),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1783,Z6410,Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z7217 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1841 u40 40),(R (R Z6514 u44 44) u108 108),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2990 u42 42),(R Z7254 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4302 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1044 u22 22),(R (R Z5510 u90 90) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2107 u42 42),Z6745,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3194,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4917,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R Z5748 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R Z6907 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R (R (R Z7808 u44 44) u108 108) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z603,Z5099,Z603,Z603⟩,⟨Z1519,Z6100,Z1519,Z1519⟩,⟨(R u49 Z2706 49),Z7099,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R Z6564 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3037 63),Z7296,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4550 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z5547 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6782,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3234 63),Z7657,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4955 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5825,Z1390,Z1390⟩,⟨(R u49 Z2542 49),Z6972,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,(R Z7852 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z645 79),Z5137,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z6164 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7126 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5395 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R (R (R Z6674 u44 44) u108 108) u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3095 u44 44),Z7434,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z294 u86 86),Z4764,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1239,(R Z5607 u96 96),Z1239,Z1239⟩,⟨(R Z2342 u110 110),Z6830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3257 127),(R Z7701 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4987,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1429 84),Z5865,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2598 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩,⟨⟨Z695,Z5169,Z695,Z695⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6232 u82 82),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2855,(R Z7170 u118 118),Z2855,Z2855⟩,Z3716⟩⟩,⟨⟨⟨Z146,(R (R (R Z4260 u22 22) u86 86) u90 90),Z146,Z146⟩,⟨(R u84 Z953 84),(R (R Z5420 u90 90) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2065 104),(R Z6714 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3126 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z353,(R Z4825 u90 90),Z353,Z353⟩,⟨Z1296,(R Z5713 u96 96),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z7745,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5053,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z6012 u44 44) u108 108),Z1491,Z1491⟩,⟨Z2664,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2664,Z2664⟩,Z3553⟩,⟨⟨(R u15 Z728 15),(R (R Z5319 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,Z6418,Z1798,Z1798⟩,⟨(R u113 Z2943 113),(R Z7224 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z5346 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1851 104),Z6538,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u106 Z2997 106),(R Z7262 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z194,(R (R Z4310 u22 22) u86 86),Z194,Z194⟩,⟨Z1064,(R Z5519 u90 90),Z1064,Z1064⟩,⟨(R u106 Z2113 106),(R Z6751 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3200,Z7631,Z3200,Z3200⟩⟩,⟨⟨Z406,(R (R Z4939 u22 22) u86 86),Z406,Z406⟩,⟨Z1356,Z5762,Z1356,Z1356⟩,⟨(R u113 Z2528 113),(R (R Z6913 u82 82) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R Z7812 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u108 108),(R Z5107 u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6120,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7105 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1901 102),(R Z6586 u110 110),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3051 127),(R (R Z7327 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R u88 Z1159 88),(R Z5561 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2214 u44 44),Z6808,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3241 63),(R (R (R Z7678 u44 44) u108 108) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z480,Z4964,Z480,Z480⟩,⟨Z1395,Z5829,Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R Z6978 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3436⟩,⟨⟨(R u79 Z656 79),(R Z5143 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R Z6192 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z889 u22 22),(R (R Z5406 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2009 104),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3101,Z7450,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4786 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1282 u90 90),Z5643,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z6839,Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5008 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3498⟩,⟨⟨Z708,Z5181,Z708,Z708⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6311,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨Z159,(R (R (R Z4270 u22 22) u86 86) u96 96),Z159,Z159⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5456 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6723,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3151 127),Z7587,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4858 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1300,(R Z5728 u96 96),Z1300,Z1300⟩,⟨Z2454,(R (R Z6879 u110 110) u118 118),Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z579,(R (R Z5075 u22 22) u86 86),Z579,Z579⟩,⟨Z1497,Z6050,Z1497,Z1497⟩,⟨Z2681,(R Z7052 u82 82),Z2681,Z2681⟩,Z3572⟩,⟨⟨(R u15 Z735 15),(R (R Z5325 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,(R Z6434 u110 110),Z1811,Z1811⟩,⟨(R u113 Z2953 113),(R Z7230 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z5351 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1863 104),(R (R Z6551 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u106 Z3008 106),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4391 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R (R Z5532 u90 90) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2170 106),(R Z6755 u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7640,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4944 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z5779,Z1370,Z1370⟩,⟨(R u113 Z2532 113),Z6921,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7840 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z5114 u90 90),Z618,Z618⟩,⟨Z1553,Z6140,Z1553,Z1553⟩,⟨(R Z2750 u118 118),Z7112,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3911 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R (R Z5377 u22 22) u86 86),Z811,Z811⟩,⟨Z1917,(R (R Z6612 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u127 Z3062 127),(R Z7349 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4740 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1168,(R Z5574 u90 90),Z1168,Z1168⟩,⟨(R Z2237 u108 108),Z6817,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7683 u110 110) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4969 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1401,Z5833,Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6986,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3458⟩,⟨⟨(R u79 Z660 79),(R Z5147 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7143 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4128 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z939 u20 20),(R (R Z5410 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z6687 u44 44) u108 108),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z3118 u108 108),(R (R Z7480 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4793 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z5653 u96 96),Z1287,Z1287⟩,⟨Z2364,(R Z6844 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R (R Z7726 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z539 79),Z5030,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R u113 Z2634 113),(R (R Z7032 u110 110) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨Z718,Z5188,Z718,Z718⟩,⟨Z1765,(R Z6335 u110 110),Z1765,Z1765⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3745⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4276 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5462 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2074 104),Z6728,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3162 127),Z7596,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4879,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1304,(R Z5739 u96 96),Z1304,Z1304⟩,⟨(R Z2478 u40 40),Z6885,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,(R (R Z7771 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5080 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,Z6064,Z1503,Z1503⟩,⟨Z2687,Z7065,Z2687,Z2687⟩,Z3585⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,Z6448,Z1815,Z1815⟩,⟨Z2961,(R Z7237 u82 82),Z2961,Z2961⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,Z6492,Z1828,Z1828⟩,⟨(R Z2986 u42 42),(R Z7247 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4296 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5495,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2099,Z6738,Z2099,Z2099⟩,⟨Z3175,(R (R Z7618 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),(R Z4907 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1310,(R Z5745 u96 96),Z1310,Z1310⟩,⟨(R u49 Z2515 49),Z6898,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R (R Z7792 u110 110) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z594,(R (R Z5086 u22 22) u86 86),Z594,Z594⟩,⟨Z1512,(R Z6087 u110 110),Z1512,Z1512⟩,⟨(R u84 Z2693 84),Z7096,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R (R Z5362 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1891,Z6558,Z1891,Z1891⟩,⟨(R u63 Z3025 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4510,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z5540 u90 90) u96 96),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6769,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R (R Z3229 u110 110) u118 118),Z7649,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4950 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5785,Z1383,Z1383⟩,⟨(R u113 Z2537 113),Z6960,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R (R Z7847 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z630 15),Z5125,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6155 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7118,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5391 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6659 u110 110),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z3092 u44 44),Z7412,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4757 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5604 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2304,Z6826,Z2304,Z2304⟩,⟨(R u127 Z3254 127),Z7694,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z496,(R Z4977 u90 90),Z496,Z496⟩,⟨Z1413,Z5858,Z1413,Z1413⟩,⟨(R (R Z2593 u82 82) u118 118),Z6991,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3467⟩,⟨⟨Z690,Z5156,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6219 u82 82) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4257 u22 22) u86 86) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z950 84),(R (R Z5415 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2062 104),(R Z6702 u118 118),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z3123 u108 108),Z7575,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4815 u90 90) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1293,Z5701,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6854 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7739 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5044,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,Z5994,Z1481,Z1481⟩,⟨Z2652,(R Z7042 u82 82),Z2652,Z2652⟩,Z3540⟩,⟨⟨(R Z723 u110 110),(R (R Z5314 u22 22) u86 86),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1788,Z6411,Z1788,Z1788⟩,⟨(R u49 Z2930 49),(R Z7218 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1845 104),(R Z6519 u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2991 u42 42),(R (R Z7255 u82 82) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4304 u22 22) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1046 u22 22),(R Z5513 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2108 u42 42),(R Z6746 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3195,(R (R Z7626 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u104 Z397 104),Z4918,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1349,(R Z5749 u96 96),Z1349,Z1349⟩,⟨(R u113 Z2525 113),(R Z6909 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R (R Z7809 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z605,(R Z5102 u90 90),Z605,Z605⟩,⟨Z1536,(R Z6103 u82 82),Z1536,Z1536⟩,⟨(R u49 Z2707 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1896 u38 38),Z6568,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3045 127),Z7297,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4578,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R Z5548 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6783,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3235 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4958,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z5826,Z1392,Z1392⟩,⟨(R u49 Z2543 49),Z6974,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u79 Z646 79),(R Z5138 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),Z6168,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2806,Z7127,Z2806,Z2806⟩,Z3658⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4042,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5396 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),(R (R (R Z6675 u44 44) u108 108) u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3096 u44 44),(R (R Z7439 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4767,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1260,Z5613,Z1260,Z1260⟩,⟨(R Z2343 u110 110),(R (R Z6834 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3258 127),Z7702,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4988,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1430,Z5866,Z1430,Z1430⟩,⟨(R u49 Z2610 49),(R Z7007 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3493⟩,⟨⟨Z702,Z5178,Z702,Z702⟩,⟨(R Z1735 u38 38),(R (R Z6274 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2859,Z7171,Z2859,Z2859⟩,Z3719⟩⟩,⟨⟨⟨Z148,(R (R Z4262 u22 22) u86 86),Z148,Z148⟩,⟨Z960,(R Z5425 u90 90),Z960,Z960⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6719,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3127 63),(R Z7584 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z354,Z4834,Z354,Z354⟩,⟨Z1297,(R Z5716 u96 96),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6875 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,Z5055,Z565,Z565⟩,⟨Z1494,(R Z6014 u110 110),Z1494,Z1494⟩,⟨(R Z2670 u20 20),(R (R Z7049 u82 82) u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3557⟩,⟨⟨(R u15 Z730 15),(R (R Z5321 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨(R u113 Z2946 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z5348 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1854,Z6539,Z1854,Z1854⟩,⟨Z3002,(R Z7264 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z199 1),(R Z4381 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1065,(R Z5520 u90 90),Z1065,Z1065⟩,⟨(R u106 Z2115 106),(R Z6752 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3201,Z7633,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4940 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5763,Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z6914 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z7815 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z615 u108 108),(R Z5109 u90 90),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6128,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),Z7106,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1905 102),Z6590,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3056 127),Z7332,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z249,(R (R Z4735 u22 22) u86 86),Z249,Z249⟩,⟨(R u88 Z1161 88),(R Z5562 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z6809,Z2229,Z2229⟩,⟨(R u63 Z3244 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4965,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1397,Z5830,Z1397,Z1397⟩,⟨(R u49 Z2547 49),(R Z6980 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3437⟩,⟨⟨(R u79 Z657 79),(R Z5144 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R Z6195 u82 82),Z1659,Z1659⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z917,(R (R Z5407 u22 22) u86 86),Z917,Z917⟩,⟨(R u104 Z2010 104),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3108,(R (R Z7463 u44 44) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1283 u90 90),Z5647,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z6840,Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R (R (R Z7723 u44 44) u108 108) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5009 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5870,Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3500⟩,⟨⟨Z709,Z5184,Z709,Z709⟩,⟨(R u106 Z1753 106),Z6312,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7186 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5458 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6725,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3152 127),Z7588,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4864,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1301,(R Z5729 u96 96),Z1301,Z1301⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6881 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z582,(R (R Z5076 u22 22) u86 86),Z582,Z582⟩,⟨Z1499,Z6056,Z1499,Z1499⟩,⟨(R u84 Z2682 84),Z7055,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3575⟩,⟨⟨(R u15 Z737 15),(R (R Z5326 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,(R Z6435 u110 110),Z1812,Z1812⟩,⟨(R u113 Z2955 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1868 u108 108),(R (R Z6552 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z3013 u90 90),(R (R (R Z7284 u44 44) u82 82) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4392 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1072 u86 86),(R (R Z5534 u90 90) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2171 106),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3225 u118 118),Z7642,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4946 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,Z5780,Z1371,Z1371⟩,⟨(R u113 Z2533 113),Z6922,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R (R (R Z7843 u44 44) u108 108) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z619 15),(R Z5116 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6148,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,(R (R Z7113 u44 44) u108 108),Z2755,Z2755⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5378 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z6615 u110 110),Z1923,Z1923⟩,⟨(R u127 Z3063 127),(R Z7351 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4747,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1181,(R Z5576 u90 90),Z1181,Z1181⟩,⟨(R Z2238 u108 108),Z6818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7684 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4971 u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1404,Z5834,Z1404,Z1404⟩,⟨(R u49 Z2551 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3460⟩,⟨⟨Z671,Z5152,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),(R (R Z5411 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6688 u44 44) u108 108),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3119,(R (R (R Z7481 u44 44) u108 108) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4795 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,Z5668,Z1289,Z1289⟩,⟨(R (R Z2369 u38 38) u42 42),Z6845,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z7727 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z543 79),Z5031,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R Z5964 u82 82),Z1471,Z1471⟩,⟨(R u113 Z2635 113),(R Z7034 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3521⟩,⟨⟨(R Z719 u110 110),Z5190,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1770,Z6338,Z1770,Z1770⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7199 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3746⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4282 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5469,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2081 104),(R Z6729 u118 118),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3163 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4894,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1305,(R Z5740 u96 96),Z1305,Z1305⟩,⟨(R (R Z2479 u40 40) u44 44),Z6888,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3318,(R (R Z7782 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5082 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z6066,Z1504,Z1504⟩,⟨(R u84 Z2688 84),Z7070,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5330 u22 22) u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6456,Z1817,Z1817⟩,⟨Z2965,(R Z7238 u82 82),Z2965,Z2965⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24411 ok24411)
