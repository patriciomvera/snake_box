import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 882798992701292586) (lf 57349)) (node (lf 8486285992611741450374) (lf 1134992876326256668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 122609640030220) (lf 13893197963) (lf 13893197963)) (node (lf 8121032805) (lf 801730896981164044) (lf 8121032805) (lf 8121032805))) (node (node (lf 11476885643) (lf 3342691) (lf 7748569360841078079544) (lf 11476885643)) (node (lf 3154436111) (lf 9298275998224501112872) (lf 3154436111) (lf 3154436111)) (node (lf 120410953392339) (lf 860280998456541222) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 7748371182666264117268) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 13087637548) (lf 945863680867319876) (lf 3691175955)) (node (lf 1499191) (lf 16107044916) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 122607895248952) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 81371645804564) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 9150287701274697891856) (lf 778263) (lf 778263)) (node (lf 138551150198940) (lf 8855401038958056620110) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827023) (lf 122609103339594) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 936838889694953508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3162443) (lf 7674692309255023198258) (lf 1335431)) (node (lf 12416524455) (lf 8265105201110486532124) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 860278798225293332) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 846777889042399244) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3178869) (lf 990893080876646456) (lf 9731956871)) (node (lf 7583686673) (lf 131952938975276) (lf 7583686673) (lf 7583686673)) (node (lf 48933972369477) (lf 105014501376038) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187076642734132) (lf 801722103438393364) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1319061) (lf 123156241842228) (lf 108858631192646) (lf 1319061)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1004411581708681284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 747687705345048612) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 9664102416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 9298140914424935563348) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 122609506025552) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 6936741474914936373286) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1351813) (lf 3293523) (lf 97864320221234) (lf 1351813)) (node (lf 8633913990596238000266) (lf 819747494782468136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510223439) (lf 81370840555540) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 990895278289027084) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3506557) (lf 891816088097570876) (lf 3422724115)) (node (lf 133602945163411) (lf 9150593961442522431532) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 122606955724842) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 7674692292762348781588) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 15033720928) (lf 114356994801744) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 119860592590926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861204) (lf 107764958199876) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007679) (lf 7231952429390097743908) (lf 1007679) (lf 1007679))) (node (node (lf 1400995) (lf 7896134284241535614992) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 9150593986731289870426) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 12818645080) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 846767996659007526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 7748515317645549535288) (lf 13356032135)) (node (lf 4094009357) (lf 136350717116456) (lf 4094009357) (lf 4094009357)) (node (lf 16175079633) (lf 909817291058266148) (lf 16175079633) (lf 16175079633)) (node (lf 7584161873) (lf 120952453791756) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801187861) (lf 981891930814890000) (lf 103361878360124) (lf 46732801187861)) (node (lf 64324987412501) (lf 131953073193006) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 936846585403932722) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 891794097865015316) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121508719730843) (lf 1008923975214694486) (lf 7785513064) (lf 121508719730843)) (node (lf 33539064504365) (lf 123159932829786) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 108858631249990) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 846766897684250660) (lf 1958079) (lf 1958079))) (node (node (lf 1026915284114751620) (lf 9150593946049359642640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973352517) (lf 122606686879756) (lf 5973352517) (lf 5973352517)) (node (lf 15369535652) (lf 14966161512) (lf 15369535652) (lf 15369535652)) (node (lf 3244337) (lf 990883184466690086) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 936842187961401386) (lf 548869)) (node (lf 2751782949) (lf 116558702215196) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 120952655151116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121032745) (lf 891802890870751244) (lf 8121032745) (lf 8121032745))) (node (node (lf 15944059559947) (lf 3342697) (lf 936849884811231288) (lf 15944059559947)) (node (lf 131403384971431) (lf 954857684640104492) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 1004403883113906214) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867109) (lf 738671709997269012) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237139) (lf 1008900885470511148) (lf 107759119564868) (lf 1237139)) (node (lf 93696104730989123407855654) (lf 1008919572671742004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 122607895478328) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 81371109064724) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 8264898028930557345808) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 9150566958536455831630) (lf 516155) (lf 516155)) (node (lf 106389051217826615441096736) (lf 111058459811914) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227907) (lf 945846088681275428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3342667) (lf 846774594265645106) (lf 1597579)) (node (lf 32438747504683) (lf 9150566931048665137180) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967755) (lf 882786897200971796) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 936849882931986444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706443) (lf 3375481) (lf 7305793462074738245692) (lf 13892706443)) (node (lf 7583637521) (lf 7896161321232462676012) (lf 7583637521) (lf 7583637521)) (node (lf 64327672045651) (lf 122606687518758) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165808402580) (lf 12482723875) (lf 108859436630086) (lf 101165808402580)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 936856481008582724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 765702103854563364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 9297978747454954586128) (lf 1319069) (lf 1319069)) (node (lf 6778691653) (lf 9150666041026793046100) (lf 6778691653) (lf 6778691653)) (node (lf 106994141370981130044981282) (lf 115455096979538) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 7231952430489609371686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 97864320385074) (lf 13221798021)) (node (lf 4094009387) (lf 963862685005807656) (lf 4094009387) (lf 4094009387)) (node (lf 53331750412305) (lf 122605479559188) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 891820483057057804) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3408255) (lf 7748569363040101335100) (lf 10403094675)) (node (lf 1089971177395601554) (lf 11677368366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400518164) (lf 122606955855914) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295481) (lf 846758101054357524) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8043618171440365453450) (lf 16107724912) (lf 115456506265682) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 107759924928580) (lf 15101305051) (lf 15101305051)) (node (lf 2105591) (lf 828752497295687716) (lf 2105591) (lf 2105591))) (node (node (lf 88253503491431971867082756) (lf 9298086833846011674640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044231) (lf 9298276025712291807322) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315726437) (lf 7248535640) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 882796792335859750) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187973) (lf 3318163) (lf 882806689819557944) (lf 1187973)) (node (lf 59927477723173) (lf 9150512894450206359592) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670224) (lf 1004418176631062564) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175186128) (lf 120953259130892) (lf 16175186128) (lf 16175186128))) (node (node (lf 10182981059645083369476) (lf 1135014318145765392) (lf 103361341620284) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 9150512897748741242926) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 105015306682418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712122552) (lf 8117504222524730900500) (lf 16712122552) (lf 16712122552))) (node (node (lf 846764701413228692) (lf 1008926174237950042) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832803997) (lf 122608835002438) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 882795693897973796) (lf 8658067569) (lf 8658067569))) (node (node (lf 56628540203047) (lf 92369446043676) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061658427460) (lf 105015708942348) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7047274567) (lf 7785513055) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 801734199945347114) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 93466273873962) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 131951865233436) (lf 7046766631) (lf 7046766631)) (node (lf 14832771269) (lf 14966128652) (lf 14832771269) (lf 14832771269)) (node (lf 8255283307) (lf 90167201529868) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887652997286160605194) (lf 3260781) (lf 945857084065988664) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 100067101294636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 1004411579695415334) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306044981) (lf 747678908983590932) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159251) (lf 11678277678) (lf 107759388131396) (lf 12282159251)) (node (lf 101717107957927) (lf 1135023662652096564) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1004413780195098684) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 6936723459416915230756) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269903) (lf 7600833256674315042832) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 9150666037728258162766) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 114362027802704) (lf 141302345474257) (lf 141302345474257)) (node (lf 3318163) (lf 90167201955876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3457359) (lf 891810590539431986) (lf 1089541)) (node (lf 102816082665643) (lf 9298167905236374257692) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 936830092729516052) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 101162049536012) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 882808888305942588) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 891817740988891178) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 7748461254658811691028) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 13826023502) (lf 111058459918410) (lf 6107144219)) (node (lf 16711622839) (lf 119859250413626) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1004418178778546244) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754468946108) (lf 7305712384087305895972) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1843361) (lf 116557896908816) (lf 1843361) (lf 1843361)) (node (lf 15369543813) (lf 9298140915524447191126) (lf 15369543813) (lf 15369543813)) (node (lf 1876163) (lf 115455701016658) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8117396146029278461990) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3277145) (lf 846777890921480248) (lf 1171591)) (node (lf 24741897609229) (lf 100066832859176) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 1004400584444756004) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 107759387836428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3539327) (lf 936852083834486844) (lf 14161207443)) (node (lf 31339638579237) (lf 8855256906177794457646) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1004403883919212594) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528305946681) (lf 7748515297854340235284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537050976269) (lf 16912769148) (lf 120953259130968) (lf 33537050976269)) (node (lf 138001260109995) (lf 131955623329876) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 1004417079401119814) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 828752499174735908) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044026257412) (lf 9298113855443775946768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 9298276037806919712880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 14966227032) (lf 7852630117) (lf 7852630117)) (node (lf 3309867) (lf 909818391173873702) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92368641507460) (lf 3473761) (lf 891813889074315320) (lf 92368641507460)) (node (lf 103365704237220) (lf 9150539916047970631720) (lf 103365704237220) (lf 103365704237220)) (node (lf 63228026216531) (lf 990882084351082532) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 7785512972) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 774711505823563816) (lf 891820484265033796) (lf 14295408787)) (node (lf 64325524299813) (lf 1135007169977434164) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917328870719638) (lf 97864320016434) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 945837291514511380) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282651873428) (lf 1117015863829921888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810909) (lf 138554572243056) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 945866978798223434) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 891802893152731172) (lf 8657969249) (lf 8657969249))) (node (node (lf 88859811120682653817520134) (lf 8043555121041219354652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 107758515421196) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 828743699054886924) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 828755796904312874) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 828760193877082162) (lf 1335429)) (node (lf 57728185999397) (lf 8855364982673246896156) (lf 57728185999397) (lf 57728185999397)) (node (lf 14765654212) (lf 12818743308) (lf 14765654212) (lf 14765654212)) (node (lf 7181262891) (lf 91266713174028) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3457393) (lf 101162318233656) (lf 3154255887)) (node (lf 3154485265) (lf 116559775957036) (lf 3154485265) (lf 3154485265)) (node (lf 8929206032956583854226) (lf 105014501244966) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389300) (lf 6936777493816350752788) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 1080959575597277230) (lf 936857580050448454) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 102266795671606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 990895278490615868) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7674593222366639472676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 95667175669776) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 8855401042256591503444) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 1004423677142073424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244301) (lf 990882085760368676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 936846586813218866) (lf 2483200005)) (node (lf 102816082649227) (lf 94569274638376) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 81370236518420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 891816085010481164) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 3375485) (lf 891816086218522684) (lf 14026940559)) (node (lf 92487031301390908245950482) (lf 8855419034664868462636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 936853737262678058) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130743) (lf 828743702544842772) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 14362001443) (lf 114356457766992) (lf 10537361547)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1004423676336767044) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468700348) (lf 801730900605157412) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 352291) (lf 131951059927056) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 9150666042126304673878) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 122609640308818) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 7674692302657953431590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 846777892800528440) (lf 11208351879)) (node (lf 59926403964941) (lf 117659019165736) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 882795693293994020) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695761) (lf 114355115524108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 107212047810576) (lf 945859283626115132) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 116559910174766) (lf 33538661834773) (lf 33538661834773)) (node (lf 120960574849172) (lf 1004411580500721714) (lf 120960574849172) (lf 120960574849172)) (node (lf 113643749955258445950943288) (lf 882786898073387028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 7785480280) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 123159664394326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 122608834773062) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 846766895805202468) (lf 2023663) (lf 2023663))) (node (node (lf 774711505958748292) (lf 8855419019271705673744) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047012421) (lf 122605478772748) (lf 7047012421) (lf 7047012421)) (node (lf 7852564517) (lf 122610311331932) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 936839989206581286) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 8117477220718175928376) (lf 5033271307)) (node (lf 103365704237220) (lf 9150548923247225389096) (lf 103365704237220) (lf 103365704237220)) (node (lf 102157552558725185994768402) (lf 90166933577764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 7231862348601457147924) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 13087604776) (lf 936856481880997956) (lf 14295408773)) (node (lf 93091568025198314593337364) (lf 14227767348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 891817741928415288) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255135803) (lf 945837293393559572) (lf 8255135803) (lf 8255135803))) (node (node (lf 270351) (lf 85771570872336) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 8265096221399022469198) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 122609103208522) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 909817292467552292) (lf 17249018097) (lf 17249018097))) (node (node (lf 100616656707719) (lf 8855220867485170778140) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 111057050353676) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781927) (lf 81371108376588) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 846770195413827626) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 891806191687614506) (lf 90117)) (node (lf 8486322021408760414342) (lf 100066027552796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 12818513932) (lf 15772377291) (lf 15772377291)) (node (lf 8121098345) (lf 828752495148040204) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624369291) (lf 3424613) (lf 936849883469054008) (lf 13624369291)) (node (lf 7449468967) (lf 95669054717996) (lf 7449468967) (lf 7449468967)) (node (lf 133605092925651) (lf 860285396503117862) (lf 133605092925651) (lf 133605092925651)) (node (lf 1126035163082014898) (lf 738671708655091732) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838659603) (lf 927836092177694764) (lf 945863681135755332) (lf 5838659603)) (node (lf 31339772796967) (lf 16643981364) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 105015709335608) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 990873288862040084) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 9150548944137946316878) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1843297) (lf 111063493083210) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 936838890231824420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3244363) (lf 846774592386596914) (lf 1597575)) (node (lf 12416524453) (lf 9150548916650155622428) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 1004396185324437524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 882806686598234124) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3277173) (lf 101162318364728) (lf 11745239183)) (node (lf 3020234769) (lf 136350985551916) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610195) (lf 122606687420454) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023543) (lf 801722104512135188) (lf 2023543) (lf 2023543))) (node (node (lf 12416458901) (lf 138546787147828) (lf 108859436499014) (lf 12416458901)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 909834889686761540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 747687705881919524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830097) (lf 954842291477315600) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 8855446078252865290324) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 114356994695248) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 801732000116785190) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1613957) (lf 3391829) (lf 990889781536456754) (lf 1613957)) (node (lf 8633913991695749628042) (lf 11274715176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 122605479460884) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 103361072824332) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3539325) (lf 909830484728037436) (lf 5570207763)) (node (lf 133603213598867) (lf 9298167914032467279916) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 990885382885965866) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 846758099712180244) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 15033172035) (lf 990907372917162066) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 123159127523406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 107759388057668) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974959) (lf 7453313358275015016484) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 9298167939321234718810) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 6980100184) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 846767997195878438) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3277149) (lf 882806687940509752) (lf 1187975)) (node (lf 7315365933) (lf 138549740404776) (lf 7315365933) (lf 7315365933)) (node (lf 15101206673) (lf 1004413778584485924) (lf 15101206673) (lf 15101206673)) (node (lf 111225898279995991999184976) (lf 6980042764) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182836931262867980292) (lf 1008895936393117712) (lf 990895279094595644) (lf 10182836931262867980292)) (node (lf 33538930286629) (lf 136351119769646) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 105015306551346) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181909238) (lf 909808495569223700) (lf 17181909238) (lf 17181909238))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304989) (lf 122608834904134) (lf 15101304989) (lf 15101304989)) (node (lf 9445859000902036996286) (lf 7305793448880598712356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368103) (lf 9298167898639304491024) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 105014769303564) (lf 7047094341) (lf 7047094341)) (node (lf 1892455) (lf 12818743400) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 91266713714726) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 936842188229836842) (lf 90119)) (node (lf 31338833174565) (lf 117658213859356) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027415749) (lf 122610311200780) (lf 14027415749) (lf 14027415749)) (node (lf 108807751488355205487820840) (lf 936838887815544844) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 15944059559941) (lf 3178861) (lf 936849885348102200) (lf 15944059559941)) (node (lf 131403384971407) (lf 1008900880973856812) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 860290894061338662) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 738671710534139924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 1008913530458210348) (lf 107759388000324) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 1080977167783411764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 882810542942093372) (lf 8120967257) (lf 8120967257)) (node (lf 9298289549712696230074) (lf 81371645935636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564833) (lf 8855193839290336739344) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 9298140911126400680014) (lf 516151) (lf 516151)) (node (lf 106390194929471084095537184) (lf 122609103437898) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3252619) (lf 945846089486581796) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3359055) (lf 7674728338052042227762) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9298140883638609985564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405666967751) (lf 1004410478975811604) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144620) (lf 945857082320945164) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 3408249) (lf 7674728343549600366652) (lf 11745222791)) (node (lf 1369155862459154472) (lf 8265096202707324796972) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 51132995624981) (lf 882810541734133802) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 12483584058) (lf 108859436662854) (lf 1269787)) (node (lf 66524279119913) (lf 113262180548666) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 1004417079266902084) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 6789203550022498926628) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805813393) (lf 102264245534736) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 9298239993616737894484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892581) (lf 122609640079442) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7305739406784581795878) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7231970454783723536440) (lf 1105927)) (node (lf 3020251149) (lf 1008898681950601256) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434513) (lf 860278799299035172) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 936856480001851404) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3441023) (lf 936852082492309564) (lf 12013707411)) (node (lf 1089973376418857106) (lf 1080959575597154350) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 105014769844266) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440164409) (lf 846758101591228436) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1286173) (lf 16644333688) (lf 990907374527807570) (lf 1286173)) (node (lf 103916399583387) (lf 117661971955796) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 122608700784708) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583))) (node (node (lf 88255274414894044227608610) (lf 8043735258429244735504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575865442498) (lf 9150666047623862812768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 14966161496) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 882796793409601574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342585989) (lf 3375457) (lf 7674737348549831868472) (lf 11342585989)) (node (lf 59926403915789) (lf 7896161319033439420456) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 105014367027236) (lf 1728595) (lf 1728595)) (node (lf 140753663541456) (lf 120953527566348) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 83418980840616371454885892) (lf 89620667072540) (lf 103361878491196) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 8265096203806836424750) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 122607492726834) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200477880) (lf 936830093333495828) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 990879889489084564) (lf 1008926176385433690) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 936859785985917002) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 882795694166409252) (lf 8658067553) (lf 8658067553))) (node (node (lf 56628003266567) (lf 774704901304713244) (lf 56628003266567) (lf 56628003266567)) (node (lf 1477237858288402502) (lf 122607894986764) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 7047274535) (lf 14966227052) (lf 7047274535) (lf 7047274535)) (node (lf 3375413) (lf 6936804527508742930474) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 6936804531906789441586) (lf 1106053)) (node (lf 57728185999399) (lf 136349911810076) (lf 57728185999399) (lf 57728185999399)) (node (lf 13960298692) (lf 12818677772) (lf 13960298692) (lf 13960298692)) (node (lf 7315742795) (lf 90167738400780) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 945857084602859576) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 102266124582956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 1004413778718703654) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 747678909788897300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 11677491246) (lf 107759925002308) (lf 14429642899)) (node (lf 101717107957911) (lf 1008923970718318644) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694859) (lf 936852082962071612) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 7231871364596804927524) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1564827) (lf 7895981161854204739600) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 9298239990318203011150) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 114355585351760) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 90167738826788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 909824989048946738) (lf 1409392645)) (node (lf 96218878664843) (lf 9298239962830412316700) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 1004417076045676564) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 101162317971468) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3506553) (lf 882808888842813500) (lf 1187857)) (node (lf 32439284441139) (lf 8265105209906579554348) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076869) (lf 1004411579963850794) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130803) (lf 828743701202665492) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 14227767331) (lf 945870276863344720) (lf 3959644179)) (node (lf 16711622825) (lf 123157785346106) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 107758515585092) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606779068) (lf 7453286336677250744356) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 15100813457) (lf 117657408552976) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 8855446079352376918102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876131) (lf 122609640210514) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 828753597881057318) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3359067) (lf 8117414170323392626744) (lf 1237127)) (node (lf 59926403964965) (lf 102265856147496) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192721) (lf 860288694903832612) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 108857557303308) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 1597475) (lf 936852084371357756) (lf 12013756563)) (node (lf 31339638579221) (lf 102266258800686) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960574963908) (lf 846774592856358962) (lf 120960574963908) (lf 120960574963908)) (node (lf 70926621024313) (lf 882786896731209748) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 51129237020685) (lf 16912449603) (lf 120953527566424) (lf 51129237020685)) (node (lf 138001260044443) (lf 136353669906516) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 1004418178912763974) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 7231970443788607258660) (lf 2056431) (lf 2056431))) (node (node (lf 95119098552453) (lf 8265105194513416765456) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 14965997631) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 120953259155548) (lf 7315693637) (lf 7315693637)) (node (lf 3326251) (lf 936839987864404006) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3490145) (lf 7674755362948341383224) (lf 1138699)) (node (lf 103365704237220) (lf 9298113868637915480104) (lf 103365704237220) (lf 103365704237220)) (node (lf 50033618214931) (lf 1004423674189283364) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 6567779561946705330196) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 11274616867) (lf 891820485338775620) (lf 117108525670547)) (node (lf 64325524299797) (lf 12482723892) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951382) (lf 97864320278578) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282853224596) (lf 1117024657037197347) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570745373) (lf 138555109113976) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 1004418179181199434) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 891802893421166628) (lf 17249050873) (lf 17249050873))) (node (node (lf 100617059377319) (lf 8264916049926136627228) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081278475) (lf 122608700391436) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911047) (lf 846758097832804364) (lf 16040911047) (lf 16040911047)) (node (lf 3522869) (lf 828755797709619242) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 828760195219259442) (lf 1597573)) (node (lf 7046897705) (lf 8043735265026314502172) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 7785406476) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 846770192460890124) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3482023) (lf 101162855104568) (lf 5301739535)) (node (lf 7583686701) (lf 117659287601196) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 122606687289382) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582258228) (lf 7231925398996240449556) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237141) (lf 1335348) (lf 936857581124190278) (lf 1237141)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 105015977771068) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 747687704002871332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 7895990169053459496976) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 9150548947436481200212) (lf 614467) (lf 614467)) (node (lf 1153045214564843680) (lf 114356189388880) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260685) (lf 90167202086948) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 945853786067976242) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 8855211866882985787432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 122605479329812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 909830483788398604) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 3391869) (lf 8117459208518689669180) (lf 14027071633)) (node (lf 92487031319405306755432466) (lf 9150566939844758159404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 936842187357421610) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 828743703081713684) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 14362001475) (lf 114356994637904) (lf 12550643867)) (node (lf 32439015923739) (lf 8855419042361449857082) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767837) (lf 107764958167108) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 801730900873592868) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 136349106503696) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 9298239994716249522262) (lf 5302181895) (lf 5302181895)) (node (lf 1892515) (lf 120959097602136) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 846767995316830246) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (node (lf 14027448465) (lf 1004410480049553444) (lf 14027448465) (lf 14027448465)) (node (lf 7584194665) (lf 990906273405468684) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 10939924496) (lf 990895278289256508) (lf 1220629)) (node (lf 64325524299827) (lf 117659421818926) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 909832140035276850) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 882786898610257940) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 7785513048) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 131955757547606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 990900776048754758) (lf 15101305045) (lf 15101305045)) (node (lf 2023647) (lf 8117414159328276348964) (lf 2023647) (lf 2023647))) (node (node (lf 1026915284316102818) (lf 9150566924451595370512) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352519) (lf 105014366601228) (lf 5973352519) (lf 5973352519)) (node (lf 6778560549) (lf 122610311397468) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 936839989743452198) (lf 3506479) (lf 3506479)))) (node (node (node (lf 5033517067) (lf 3228003) (lf 909828286778523704) (lf 5033517067)) (node (lf 12617883812) (lf 8855446054063609479208) (lf 12617883812) (lf 12617883812)) (node (lf 102158438002440724053245970) (lf 90167202013220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 7305649324896429572116) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 819749701120606252) (lf 936856482417868868) (lf 117108525670533)) (node (lf 93091568007182266614972436) (lf 14362001460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973401685) (lf 1004411580903374904) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 990873288056700948) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 8043483056850111528976) (lf 221207) (lf 221207)) (node (lf 139100905906333) (lf 8855392031758801862734) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843423) (lf 990902975072010314) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 936838888352776228) (lf 17249018081) (lf 17249018081))) (node (node (lf 100617059360903) (lf 10469408796) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 122609103093772) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15503777959) (lf 81371645247500) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 846770195682263082) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 891806191956049962) (lf 155653)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 6376062988) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 846766893925957644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3211625) (lf 8117504242315940200504) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 8264925065921484406828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211795902611) (lf 1004400584578973734) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306159701) (lf 8117306064141126238228) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175943) (lf 954857689941966892) (lf 945863681672626244) (lf 3691175943)) (node (lf 31339772698647) (lf 16912449588) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 122607895412792) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 990873289130475540) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 92368640737296) (lf 1319067) (lf 1319067)) (node (lf 138551150084252) (lf 9298122896727891165262) (lf 138551150084252) (lf 138551150084252)) (node (lf 53332555800657) (lf 111057922941002) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 945846087607533604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3260747) (lf 846774593460338738) (lf 1204363)) (node (lf 101166412513444) (lf 8265123215508996046876) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 1004400583371014164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 891813885987192844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892722831) (lf 3309941) (lf 101162855235640) (lf 13892722831)) (node (lf 7583670313) (lf 138550008840236) (lf 7583670313) (lf 7583670313)) (node (lf 48933972369429) (lf 105014501408806) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147507) (lf 801722104780570644) (lf 8121147507) (lf 8121147507))) (node (node (lf 1515669) (lf 12215148598) (lf 990900776652734534) (lf 1515669)) (node (lf 31339772813353) (lf 131953610063926) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 6936741473815424745508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830173) (lf 100065222246416) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 122609506091088) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 801732000922091558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 990889782341763122) (lf 11074183301)) (node (lf 1417261) (lf 927833887449972776) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 81371108990996) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 103361341259788) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 3359103) (lf 8117477222917199183932) (lf 5570453523)) (node (lf 837769598262853778) (lf 9298239971626505338924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 1004423674591936554) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 8117414150532183326740) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 15033983072) (lf 115455700959314) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 131955220676686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441811996) (lf 122608700719172) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 7674674287159932289060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1351717) (lf 8855364976076177129488) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 9150666044325327929434) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 14966128728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 7305793449980110340134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342585991) (lf 3293533) (lf 882806689014251576) (lf 11342585991)) (node (lf 7315234829) (lf 8265069178910537269288) (lf 7315234829) (lf 7315234829)) (node (lf 16174948497) (lf 936838888822538276) (lf 16174948497) (lf 16174948497)) (node (lf 140753663541456) (lf 7248478220) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981046450943836164) (lf 1008913528579162128) (lf 990895279363031100) (lf 10182981046450943836164)) (node (lf 33538930286613) (lf 138550143057966) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426781003799) (lf 97862910935090) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754200477880) (lf 909808496374530068) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719763613) (lf 1080981565829988387) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 108864469827654) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 7674728330355460833316) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 9150666003643397701648) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159877) (lf 122606955347980) (lf 7047159877) (lf 7047159877)) (node (lf 7449944167) (lf 7785480287) (lf 7449944167) (lf 7449944167)) (node (lf 3326257) (lf 91267250585638) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 93465468403754) (lf 155659)) (node (lf 57727112241189) (lf 119857237147676) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832771275) (lf 12818645004) (lf 14832771275) (lf 14832771275)) (node (lf 1925227) (lf 90165859352588) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 3195245) (lf 945857082723811384) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1080958476085526572) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 882810541465698342) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 6789149498030877360148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 1080958479508570156) (lf 107759924871236) (lf 1499287)) (node (lf 93696104730989123407757334) (lf 963886874261880884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 882808887433527356) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2072701) (lf 81371645968404) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 9150341744470226436112) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 8855446074954330406990) (lf 516143) (lf 516143)) (node (lf 106390194929471084095471648) (lf 945870277333106768) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 990882084149723172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3408207) (lf 882803390479368242) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8855446047466539712540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858267791) (lf 1004411578487455764) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314407980) (lf 101160975794188) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892706439) (lf 3424633) (lf 882808886963765308) (lf 13892706439)) (node (lf 11216124825265393434640) (lf 8855392013067104190508) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135158341) (lf 882798991828877354) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798679) (lf 7453313349478921994260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378259) (lf 12482797626) (lf 111058459754570) (lf 1946378259)) (node (lf 12416639145) (lf 116560715481146) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 945863686705791044) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 6936777502612443775012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813469) (lf 9150422809263519252496) (lf 15100813469) (lf 15100813469)) (node (lf 15369674949) (lf 8265123247394833252438) (lf 15369674949) (lf 15369674949)) (node (lf 1925349) (lf 990907373118521426) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 7453313359374526644262) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 7453331383668640809016) (lf 4764917767)) (node (lf 7315234859) (lf 1080956277062271016) (lf 7315234859) (lf 7315234859)) (node (lf 7584096337) (lf 1004393987374891044) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 107758045659148) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3473791) (lf 8117504244514963456060) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 1135002771930906670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 122606955888682) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077785) (lf 7305793440084505690132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025421) (lf 16644595832) (lf 115456506396754) (lf 33537051025421)) (node (lf 138001394393243) (lf 119860995244116) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 909835989198389318) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 828752498369429540) (lf 2105567) (lf 2105567))) (node (node (lf 88255274378863047984037892) (lf 8265096187314162008080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 9298240000213807661152) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 12818743384) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 891803991590617126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1384581) (lf 3408225) (lf 891813887195267128) (lf 1384581)) (node (lf 59927477723149) (lf 8265096200508301541416) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 90166329540644) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 7248609292) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10182981059645553156100) (lf 10940022812) (lf 103361878523964) (lf 10182981059645553156100)) (node (lf 64325255864341) (lf 8265123225404600696878) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 105015306715186) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181909176) (lf 936830093601931284) (lf 17181909176) (lf 17181909176))) (node (node (lf 8117414157133615939732) (lf 1117012562409111587) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 138553498501216) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353181) (lf 936859779543466058) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 882795694703280164) (lf 8658034801) (lf 8658034801))) (node (node (lf 56628540137479) (lf 94568469331996) (lf 56628540137479) (lf 56628540137479)) (node (lf 1477237858288402500) (lf 122608163454988) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 7449927719) (lf 738671705165299724) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 7453313361573549899818) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 7231952437086679138354) (lf 1138821)) (node (lf 3825541157) (lf 138548935098396) (lf 3825541157) (lf 3825541157)) (node (lf 14765654218) (lf 7248535564) (lf 14765654218) (lf 14765654218)) (node (lf 7315742763) (lf 846767993437601804) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997286160605188) (lf 3342701) (lf 990893079266000952) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 8855274919476792344620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 945860936248999974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 765693308298412052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 13087653934) (lf 107759925035076) (lf 12282159239)) (node (lf 135802102669491) (lf 1008926169741606964) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 105015977639996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 7305658340891777351716) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826971) (lf 8264916043329066860560) (lf 1826971) (lf 1826971)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 122609505861712) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178765) (lf 990882084955062308) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 8117504239017405317170) (lf 2483134469)) (node (lf 129204361732267) (lf 9298275991627431346204) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297862) (lf 1004418175557320724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 101162854842380) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3187075) (lf 7453376421863937851452) (lf 5435957261)) (node (lf 63225878454323) (lf 9150548925446248644652) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672078421) (lf 909820589593149482) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 8117396136133673811988) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 14227767363) (lf 990906273405534288) (lf 6107389979)) (node (lf 136351858475176) (lf 131953878499386) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398294557) (lf 122608700555332) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 7674647265562168016932) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 303139) (lf 119856431841296) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9150593984532266614870) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 115455969452114) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 828753598149492774) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1368199) (lf 3391835) (lf 846777891995222072) (lf 1368199)) (node (lf 33538124898317) (lf 113260972589096) (lf 33538124898317) (lf 33538124898317)) (node (lf 12396716473473078771728) (lf 1004403882979688484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 108858631045132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 945859281747066940) (lf 14161240211)) (node (lf 64325255864371) (lf 8855274920576303972398) (lf 64325255864371) (lf 64325255864371)) (node (lf 120960574963860) (lf 882810542271004722) (lf 120960574963860) (lf 120960574963860)) (node (lf 66527500640313) (lf 8117450179329202356244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 16913031292) (lf 120954064437336) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 138552693194836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353243) (lf 108857557303359) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 7305757420083579682852) (lf 2056415) (lf 2056415))) (node (node (lf 125905692598437) (lf 8855401004873196158992) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399685) (lf 12818571352) (lf 5436399685) (lf 5436399685)) (node (lf 7315693605) (lf 122610311299164) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 8117504232420335550502) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 7748542339243313807416) (lf 1006739467)) (node (lf 11611226276) (lf 8265105207707556298792) (lf 11611226276) (lf 11611226276)) (node (lf 63228026183699) (lf 90166933315620) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679219) (lf 6789140490831622602772) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 11275624488) (lf 936856480538820676) (lf 10537312389)) (node (lf 64324987297813) (lf 1135009369000722484) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 122607492825138) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332443) (lf 945837292588253204) (lf 8255332443) (lf 8255332443))) (node (node (lf 270363) (lf 6420169578360718196752) (lf 270363) (lf 270363)) (node (lf 103916399599773) (lf 7896161339924160348238) (lf 103916399599773) (lf 103916399599773)) (node (lf 778331) (lf 111063492919370) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 891802893958037540) (lf 17249050865) (lf 17249050865))) (node (node (lf 96218610196615) (lf 9297933718055750565916) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 122608834625548) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911015) (lf 936830091722391564) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7453331375972059414570) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 828760195756130354) (lf 1138823)) (node (lf 101716168335525) (lf 8265096193911231774748) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523139655) (lf 14966226956) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 93465736462348) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3506545) (lf 990893080071340088) (lf 5301985295)) (node (lf 3154452497) (lf 119858310889516) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 990896932522786854) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 7305712375291212873748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 1597492) (lf 936857581929496646) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 103361073111100) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 8117315080136474017828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 8855220860888101011472) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 876645) (lf 114362027966544) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 90167738957860) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3227987) (lf 990889780731117618) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 783718697629237288) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 936852081955274764) (lf 7449731119) (lf 7449731119))) (node (node (lf 114359947894926) (lf 3416479) (lf 891816087292264508) (lf 114359947894926)) (node (lf 102816619585683) (lf 9298140892434703007788) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 1004417077522071594) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 7231970434992514236436) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 14362894422) (lf 990906274210873424) (lf 14698127515)) (node (lf 67623924949019) (lf 116562057658446) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057693) (lf 107759119622212) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 801730901410463780) (lf 1056887) (lf 1056887))) (node (node (lf 1351843) (lf 138548129792016) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 9298276023513268551766) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990891) (lf 120952655151192) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 8117414160427787976742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 7453367412465659838520) (lf 11208417415)) (node (lf 3020201997) (lf 123156577386536) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353743) (lf 891817740586237988) (lf 132506252353743) (lf 132506252353743)) (node (lf 8657969261) (lf 114356189265932) (lf 8657969261) (lf 8657969261))) (node (node (lf 29139004465171) (lf 13087408144) (lf 103361073053756) (lf 29139004465171)) (node (lf 29140480991253) (lf 119858445107246) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 909824987639660594) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 891794095985967124) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 103914386186389) (lf 981901277938794580) (lf 120954064535644) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 136353804124246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 1004423676470984774) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023615) (lf 846766896878944292) (lf 2023615) (lf 2023615))) (node (node (lf 8412490009117514285188) (lf 9298140877041540218896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047094343) (lf 122606552645644) (lf 7047094343) (lf 7047094343)) (node (lf 107598678076773038304034852) (lf 12818677864) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178801) (lf 945847188192903206) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11476787339) (lf 3260771) (lf 909828287046959160) (lf 11476787339)) (node (lf 1433647) (lf 9150593959243499175976) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 122606553235492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 7453223277486374420500) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 11543085091) (lf 945863679793578052) (lf 954848892909928580)) (node (lf 93091568025196665124454420) (lf 14630469684) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 1004418177973239864) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 81370840498196) (lf 16980599019) (lf 16980599019))) (node (node (lf 778267) (lf 8264843985735028801552) (lf 778267) (lf 778267)) (node (lf 103916332482716) (lf 9298113889528636407886) (lf 103916332482716) (lf 103916332482716)) (node (lf 1827035) (lf 111063493050442) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 8117504231320823922724) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715398561535624495238) (lf 981870486713958428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 114355585286156) (lf 14698537163) (lf 14698537163)) (node (lf 1108016365720617126) (lf 747687700647411724) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522871) (lf 846770196219133994) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 936842186887659562) (lf 286725)) (node (lf 1384489) (lf 113260167282716) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 14965997580) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584161833) (lf 882795691481792524) (lf 7584161833) (lf 7584161833))) (node (node (lf 909820593553129611) (lf 3228009) (lf 936849884542795832) (lf 909820593553129611)) (node (lf 96218744414351) (lf 11543150636) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 860288695038050342) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306159669) (lf 738671709728833556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 990899676335767620) (lf 5838921751)) (node (lf 65424767508519) (lf 954876376337989684) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 105015709433912) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 990873289667346452) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 7600815242275805528080) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 8265123242996786741326) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 122609103372362) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 8117513238520078680100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3293515) (lf 846774593728774194) (lf 1335435)) (node (lf 1400875) (lf 8855419025868775440412) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 882810540257738772) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 909828284765110284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3252619) (lf 101162855268408) (lf 11745222795)) (node (lf 7583670289) (lf 8265069181109560524844) (lf 7583670289) (lf 7583670289)) (node (lf 51132995625029) (lf 105014501474342) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 801722105317441556) (lf 8121147495) (lf 8121147495))) (node (node (lf 1515681) (lf 13087719478) (lf 108858899759174) (lf 1515681)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1004413780731969604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 765702103586127908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830161) (lf 8264961079325340647440) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 115461539430482) (lf 876611) (lf 876611)) (node (lf 3227925) (lf 6936804525309719674918) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 97864320352306) (lf 13221666949)) (node (lf 3020251173) (lf 954855485616848936) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192783) (lf 122605479493652) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 103361878130700) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3383707) (lf 909830485801779260) (lf 10134659219)) (node (lf 1089973376620322978) (lf 9298276000423524368428) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 105014769811498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 846758100785922068) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 16107462768) (lf 115455969394770) (lf 14698373275)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 107764958265412) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105595) (lf 7748461263454904713252) (lf 2105595) (lf 2105595))) (node (node (lf 29140078370853) (lf 9150512881256066826256) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173319) (lf 9298239996915272777818) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876069) (lf 12818677848) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 7674728331454972461094) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3342685) (lf 882806689282687032) (lf 1384583)) (node (lf 33538124849165) (lf 8855364989270316662824) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 1004417077119418404) (lf 132506252353681) (lf 132506252353681)) (node (lf 17181843694) (lf 7785349132) (lf 17181843694) (lf 17181843694))) (node (node (lf 10182981059645553156114) (lf 1080953530431176720) (lf 990895279899902012) (lf 10182981059645553156114)) (node (lf 64325524332597) (lf 8265069182209072152622) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 122607492595762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477880) (lf 936830092259754004) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719730837) (lf 1117010366271782998) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064438813) (lf 138553095848026) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353237) (lf 122608834936902) (lf 16980353237) (lf 16980353237)) (node (lf 8658067577) (lf 882795692824231972) (lf 8658067577) (lf 8658067577))) (node (node (lf 30239724199943) (lf 756690502795198492) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159889) (lf 105015306240012) (lf 7047159889) (lf 7047159889)) (node (lf 7986815079) (lf 14966227048) (lf 7986815079) (lf 7986815079)) (node (lf 3162419) (lf 91267250618406) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 93465736970282) (lf 286739)) (node (lf 3825541159) (lf 123155772080156) (lf 3825541159) (lf 3825541159)) (node (lf 14832722117) (lf 6980100108) (lf 14832722117) (lf 14832722117)) (node (lf 7449976939) (lf 90166933094412) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652990688889487364) (lf 3244397) (lf 8117513249515194957880) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 1135001672419278892) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1004410480183771174) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306045013) (lf 6936723450620822208532) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1761431) (lf 11677319203) (lf 990899677946413124) (lf 1761431)) (node (lf 93696104730988573316399126) (lf 1008922871206674484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 909830485197799484) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 6789149506826970382372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269911) (lf 94567664025616) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 9150593980134220103758) (lf 1564859) (lf 1564859)) (node (lf 106390194929471083827036192) (lf 1004418179583852624) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 90166933520420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 882803391284674610) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9150593952646429409308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 909808494965243924) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590572) (lf 990893079265738764) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892968591) (lf 3449251) (lf 882808888037507132) (lf 13892968591)) (node (lf 1369155862324903952) (lf 9150539918246993887276) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 46734814781461) (lf 1004410480452206634) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7674674278363839266836) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959660571) (lf 13087752250) (lf 111058459885642) (lf 3959660571)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 945863680263340100) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946140) (lf 7231925407792333471780) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319057) (lf 113259361976336) (lf 1319057) (lf 1319057)) (node (lf 14295801989) (lf 9150566962934502342742) (lf 14295801989) (lf 14295801989)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 828753596807315494) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 7674692312553558081592) (lf 4765048839)) (node (lf 33538124898341) (lf 1134999473396023336) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223377) (lf 1004396186398179364) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 107759119400972) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3506559) (lf 936852083566051388) (lf 12013723795)) (node (lf 33538930286643) (lf 100067235512366) (lf 33538930286643) (lf 33538930286643)) (node (lf 117112149942421) (lf 860288695843356722) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 7674728321559367811092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537319477261) (lf 16912449571) (lf 115456506429522) (lf 33537319477261)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 1004413780866187334) (lf 14832853205) (lf 14832853205)) (node (lf 2105535) (lf 828752498637864996) (lf 2105535) (lf 2105535))) (node (node (lf 88255274414891845003001860) (lf 8855391997673941401616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 9298276029010826690656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 7785406552) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 891803992664358950) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1384593) (lf 3440993) (lf 891813888269008952) (lf 1384593)) (node (lf 103915460059301) (lf 8855392010868080934952) (lf 103915460059301) (lf 103915460059301)) (node (lf 63228026200147) (lf 122606553071652) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843664) (lf 7785480204) (lf 17181843664) (lf 17181843664))) (node (node (lf 10537312403) (lf 13087506460) (lf 7674737355146901635140) (lf 10537312403)) (node (lf 33538661720085) (lf 12214255668) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 122607492759602) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 936830094138802196) (lf 8389615731) (lf 8389615731))) (node (node (lf 990895282853224602) (lf 1080987066810892384) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 136355548954736) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976811344028) (lf 1004417079669555274) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 891802892078989348) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811084653856798556166) (lf 7822194192156302082076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 107764957872140) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 801722100888010764) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 828755795830571050) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 7674674294856513683506) (lf 1204357)) (node (lf 7046766629) (lf 8265069172313467502620) (lf 7046766629) (lf 7046766629)) (node (lf 14765605060) (lf 14966161420) (lf 14765605060) (lf 14765605060)) (node (lf 8255266891) (lf 91266444738572) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3285391) (lf 101162049798200) (lf 1171471)) (node (lf 3154485289) (lf 113261241024556) (lf 3154485289) (lf 3154485289)) (node (lf 8929188018558074372242) (lf 1004418176765280294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 6789203541226405904404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 1080959575597105187) (lf 909835983359918150) (lf 14429642887)) (node (lf 100617327796375) (lf 1080987063388209204) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 103360469073980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 7453232293481722200100) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237135) (lf 8855211853688846254096) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 8265105231896812109908) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 990906273606893648) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 990882085223497764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 936846586276347954) (lf 4630618117)) (node (lf 102815948431499) (lf 774711498374479912) (lf 102815948431499) (lf 102815948431499)) (node (lf 8191291231262545068174) (lf 105013293285396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 882808885621522444) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728588) (lf 3219847) (lf 7674737350748855124028) (lf 10035389081661512728588)) (node (lf 32439284424723) (lf 8265123224305089069100) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076821) (lf 1004413778987139114) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 828743702276407316) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 14228676692) (lf 114356189331536) (lf 10537361555)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 990899676537126980) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104999932092) (lf 801730899531415588) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 5839118407) (lf 9298167937122211463254) (lf 5839118407) (lf 5839118407)) (node (lf 1990887) (lf 122609640243282) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7453331373773036159014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3473755) (lf 846777892263657528) (lf 1630343)) (node (lf 59927477723179) (lf 116559507521576) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101206735) (lf 882810541331480612) (lf 15101206735) (lf 15101206735)) (node (lf 7584211053) (lf 108858899480588) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161436819) (lf 774708755769425936) (lf 945859282820808764) (lf 14161436819)) (node (lf 33538661834789) (lf 113261375242286) (lf 33538661834789) (lf 33538661834789)) (node (lf 117112082825364) (lf 891817741525762098) (lf 117112082825364) (lf 117112082825364)) (node (lf 113643749955258445950943320) (lf 882786897804951572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51131384569869) (lf 1008919577168183374) (lf 7248609368) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 119861129461846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 108858027212870) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 7674692301558441803812) (lf 2056383) (lf 2056383))) (node (node (lf 125905424130181) (lf 8265123208911926280208) (lf 125905424130181) (lf 125905424130181)) (node (lf 5973270597) (lf 105013292728332) (lf 5973270597) (lf 5973270597)) (node (lf 7852564549) (lf 120953527591004) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 936839988938145830) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 909828285704781880) (lf 2885787659)) (node (lf 12617883818) (lf 8855401018067335692328) (lf 12617883818) (lf 12617883818)) (node (lf 102158438020456222141603906) (lf 105014367158308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111830139851395719213236274) (lf 6936714443421567451156) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295474325) (lf 11274838056) (lf 936856481612562500) (lf 14295474325)) (node (lf 93091568025198314593337380) (lf 13825065012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 860290895269298232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266875) (lf 945837292856688660) (lf 8255266875) (lf 8255266875))) (node (node (lf 270359) (lf 6715317483540607893520) (lf 270359) (lf 270359)) (node (lf 139100906021037) (lf 8043735292514105196622) (lf 139100906021037) (lf 139100906021037)) (node (lf 778327) (lf 111057050468426) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 909817291662245924) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005338443943) (lf 95667980976156) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 111063492804620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781959) (lf 81369766199308) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 7674692304856976687146) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 7231970451485188653106) (lf 1204359)) (node (lf 11342766245) (lf 9298113862040845713436) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 1004392886789505044) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 97864319909900) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3424627) (lf 990893080339775544) (lf 9731956875)) (node (lf 7583686697) (lf 123156845821996) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076883) (lf 1004423674323501094) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 7674647256766074994708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1515671) (lf 119857706909748) (lf 990900775847395398) (lf 1515671)) (node (lf 9076653869361651826838) (lf 117659958689846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 891820484734795844) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 747687705076613156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 9297942718657935556624) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 8855419056655101018196) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 114356457824336) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 90167738990628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3277139) (lf 97863514914866) (lf 1220741)) (node (lf 8633859947400709554314) (lf 95668786282536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 105013293416468) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 103359999082508) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 3441021) (lf 891816087560699964) (lf 1204243)) (node (lf 133603213631667) (lf 8855446056262632734764) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 105014769680426) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 7453331363877431509012) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 14631329882) (lf 114356994768976) (lf 12550627475)) (node (lf 94902964506261946789871642) (lf 117661569302606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 122608700686404) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 6936804524210208047140) (lf 1007735) (lf 1007735))) (node (node (lf 1368227) (lf 7822347307946563190800) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 8855446081551400173658) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 122610311200856) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 846767996390572070) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 7674728341350577111096) (lf 13355901063)) (node (lf 7315234853) (lf 131952670539816) (lf 7315234853) (lf 7315234853)) (node (lf 123709085573265) (lf 1004411579561197604) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194641) (lf 114356457701388) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004465157) (lf 927831143100301328) (lf 103361341489212) (lf 29139004465157)) (node (lf 64324987412517) (lf 123156980039726) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 936853737799548978) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 891794097059708948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230805) (lf 1080980466318344227) (lf 120954064568412) (lf 121506572230805)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 108864469794886) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958111) (lf 846766897147379748) (lf 1958111) (lf 1958111))) (node (node (lf 1026913085091496068) (lf 8855446040869469945872) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159879) (lf 105014500835340) (lf 7047159879) (lf 7047159879)) (node (lf 15369543845) (lf 7248609375) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 91266445148198) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13624270987) (lf 3309923) (lf 909828287583830072) (lf 13624270987)) (node (lf 3154468903) (lf 9150666016837537234984) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 122606553301028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 7674584206371291693076) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 11544059948) (lf 8117513256112264724548) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 15033172020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288983) (lf 105015709204536) (lf 6510288983) (lf 6510288983)) (node (lf 16980599003) (lf 81371108933652) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 8855139796094808195088) (lf 188431) (lf 188431)) (node (lf 138551150198956) (lf 8265105228598277226574) (lf 138551150198956) (lf 138551150198956)) (node (lf 1827031) (lf 111057654505546) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 936838889426518052) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8486322024707362447522) (lf 1008892084880834588) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 115461539381260) (lf 15772278987) (lf 15772278987)) (node (lf 8121032807) (lf 765702099425329164) (lf 8121032807) (lf 8121032807)) (node (lf 3359035) (lf 7674728333653995716650) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc3d482170f191ea63398675211a035c80c478d88f63d243e48eb30072426c0e687a9036a171c0e787c30f1a228c3e0878b111e1e44831909923ea208638c84c30d3d1f260e685b30b62426c23d8f490f521e448318043005e02fc84c81b50b8e16b406590190cea47f43de87830fce0aec19b87c91fde090c8fb88211f5d47de84d81cd08f63d243d485b30b621e448318043005e032c80c81b50cea171c84c91fd0f7a1e0c066908d23ee12a484a8879073a17ac2d48613081e41da410ccff1a020a1c41047c98f9211ec11382748f9311ec7a4909b039a1ea43c89063213216cc2d88043005e032c80c80bf036a19d42e391fd0f7a1e0c3f382bb066e1f2415c830110f21f34066908d073a16b42d582411fde18542d485eb1f5e38b4102807704fa08b23e4c5b30b5a091412987c8a3fb47e471651fb842e3d228fcc1b5006a09ac0e851f78f821f0c3c5878d111e228c34f871923eb4254208840f1c5a420c83b91f384d6221632c880f8c2618aa3d4c5b30b620bd416f8eb3203200fc065802e8f2311ec7a4803d072e06d484d85c70f5200fc75982f5239e20543c887c5042e073a3d4c47b1e9200f40da81cd2136171c2d985b1005e1ea440a87910f8a085c0e782f505be2214759447b839a426c2d985b100824264017847b0cb6177c83190990b8e203c716488581964062407c245006e1ea4408878b111e18b4315871b0c2a41441378fee88f707342d985b1008200bc71691f308f51ea61cb91cf07563acc25680cd21191e1e30a82590c5511ee2ef9063006e02fc1cb909b0b8e1e1c75980cb019a40648468675095a0eac4068783107611ec26d85b10b560f641e8906c8f0f177c831803721320e5c84d85c70b6613148e7880f1022204c3c3878b0f1a221444787a923ea081c10f8faf0bd60994305862d0d1a03a28fac04103b147ce32d9098a3cf06a409447c984823fba0e6c1cd0f92177c8f390628f9307347a480351c59073602a8faf00ae41b43e481cd23e30f6483151ef902247a6453888e839b06dc84d85c70b6616b42ef8f49213208340e681cf048a094c13482df23d23fba3e4c05720da0f6483187c90bbe3d228f5c27f1fdd1f2684c805720da17a402a8faf0f7a1e0c3e4804b036e08340f88301038a21e41cc85c70bc20f7484191eb0b52184c2059076a3db1c6c34f51eb803e426c2d985af0cea0b2480c51dda3ba1f328f4c24120a20d1c80c40298052418a8f2c21722e1208609080c6862f425c0da85c70b6616c42d785ab19fe34048e4917103a23acc103820d05e2011c0658faf05960b248288055062e08041a4802f014e04840d044ed8d86046418e40298052479483b4029a12e479c276880d0f0620841cb85ab00e600a400e83d920da0f3c20d83f90c2642628f3c0371c5913b684d83970b8e0eac24e91cf097e12b47599095211a479c01485af004a12640a284970b56007400a8cff1a020f3c27680a90342058c07e51e5a3ca479e83683d9212d47962d58029003a0f3c21391e3a10647861f19096a3bf20848eec8b5101947663c5888f23ad009e2d78027004a177c84d8f49006a074416f82cb2031475684c85df1e92476c84b85c70b5601cc1cd91d5210619648ec862b23360fe28edc26b1c594766014801d083610741e7906ca3ab4264309839b0bbe3d2484d85c70b5e01cc014802523aa3acc716826b23b2104484a87190192222c3c1882107f6143c28884992119476684c86130736426c2e384d1099e425484687190a2203248cd83faa3ab475471651d78cb618aa8eac0392132426c03981b504d647243e084110f1642543cc81530125474e41088b50f794746090811b0341473e2eb803b098a0eaa8e6c67f0e120b2a8e5c4b1018603aa8e4c5d905ea07428e3c6c3023213ca8e2c1a50306162c3db88c710d5470e07591c18f8646fe44b87a8a37b208445a8794a377054c04a51b98312061c1498759063d18c632282928b3715ec2cd462d8c621674316466f824604740d046698cd21d2c33740c98c2618ba063c0c9018e06828dbc7e7116a22828dac64f087146ce1c982908e731604327843c8e6f1cdc3a38738a347002400191a2a363160421c5199a3321f328d7c8b5104146b645a87cca3571c6c31751a9821e068241fc78d107d469e3c38884a34b177c0f051a38c260fe28d0c823114e20f28cfc8270fa14676317919b9042466645a888a8f9722dc3e5428d87260a32413c791104d465e45a87c8a32b0e7c1d941e1837a07828c9c8710f47226c3d151918226045c017518f822a0444017518d82160424017518b8dfe04f4292518980c2080a8c3c7ff118e22e2035c0cb05910196032806b005d46163a7874b04660a428c1d183164e0c945305183864e0cac528518184be09741238e1ca2ff3e441328e0ca2fb3e7c1328e12a2f709941258ffaa043198432f90a2859f4084167901705b6422a167c2e7059e40e2810d021209e0b548695179831206440b75177a1420bc47a5517587ce42ba8b8c1b5039945ae0df85b7057e08128b4d16b22d245c47b082d1205145ce3a78747046e0d6a8b5d16b05ce0b3c1718f3ca2e30b541758f2ca2df252446e916d854224528b4d16922d745ac16d82f11e5545ae7a882d7203945a679f901305be41628b3c65f0cc243a28b2c74f0e9a458e02c805d0341) (ReplayFast.packedGroup 6 0x229c41147e1914e1f823ccc8a70f3120de45b88368fbf22dc3ef4879916a21e23c0c8b50f0120ee45a883a8e8b23343a2489f91a21d12441c8c90e892206467874490ff232c3a2487d918a1d1233bc89f0ced177644185dc8b5321f42d4487b90f616a243cc8790b511eee44085a88f7321fc2d441838f72060a3dbc7bb03051e4e3db818280231e4c008478f8f1e00423c4c78900211e163c280108f031e0400847b1834a15cc2c6886d117a1ec4097815911761bcc392886b118e1ffc1708342a53f102421384188f5306d42e887a8867f0e2419f434387120d0a1a2c389068914562ba851489cf15dc27344e98aee13a2212c57908490fde1cd83f687f70e6c1fd43f587360fd223ec39d08f9162e2b9858a8b0f15cc2c345898ae61622942c21f250949ee1c7927a87670e7c1d952558ea64952929c1bf24a548c62bf9230a4930e3c924525b874a496a90ac1a7242948b630c922ca40b1a0490251cf872e473a8fcc5d523f1476e0d691da862f015c18b51cd838647328fbc38923ed18c61c98630a31715648c5529d8bbe444a147c393051d0a561c9829483bf06f40ef41d9837a07620edc1bd03b510f62c0843c8477070411d423f838208fa11ec1c1047914862be852088130e8c204406b838601aa21bc581086d10d62c084348877160421d431b87220c6a18fc391063d0c861c8832089270e94249435d871e0d721abc38f06ad0d561c78354840706fc10141ff837e07fa102c1bf040909060e08240858b070c16242c983860b2224dc3a5093512561d2849483fb06fc0fe43d187420f4227bc57f09ed13d62bf84f489e715fc279431987220c6218ec391063946160539184859b070c16642c783860b1a165c1c30595090e0e0824287a70e841e943cf87420f3a1e5c3a107950f361d083cc89330e9424c44ef8afe13ba278c57f09e1165e2bd85968a5315f429445258afa1492291c57d0a45149e2be85268b2b15ec2ca45938af6164a2ccc57b0b314a461d09290a5170cc49455251874a494291fc1c1247d489e0de9226a38f15fc8e34173838605ca276c39109d90a460fe82030bea0a4294dc0cd01f9480e06680c72462480a3d5c8690f5603a2426c87510991fe645787f8a53319143335297827605a294ad22111494a4e02c928f04014a4603085fb07a54a3e05580a7005d4a362dc802304014a2e1c886b9021a0c728b9c14322e54a2615182a5137143f687e84a3097a12e476850fda1fa12c42568ed2a1fb3bc426290fc892f0e9424b52878726028c3185285837a010492985ab03b943fe25890fea507051404f81a0a5031dbc283853b24de49fe0d2887702b21ed640587b4a4fb04d437c846d0a2949ee38083568b1f15cc2c752798a0e13f453a43b380860eca93bc6410c7e171293ac391021a0c62939c6d724e321bc456c8af115949be2b981a50a76162a936cb5116b611b45b1526b9db644342529104a4d33c1c88784af2295499e3a487510e5d125e3408496a4cb0e941cf84d6a4c704e40b452618eea1cc292fc57f2312494c35f84f4892f035c24b51f58eea47d492785c486b30e3c1ac525d8c2a01dc2d4822d11021f4e40487d2a4b7033424c5259a49e494a92bcc7318d2127c63752558e961cd2929c055040549462be857f0925493e2fc85f50ec549361188356857306ec15c524b85422b8a924c70106b147d63ba91f4a48f0e9424b5245821a0c7a1adc38f06b5490e1c7870106b5490609d816ea47f18840428240a47b1d9c3468724a47706ac05e429387260a4a70dd23b1c360934722523b84c6092470e517b84c245ea115c1b900ee08aa91cc28f246f193432485c4845f06e403b822ea453096491452358ea21d1c37552338ed21c92918c10f09e548be01b922aa45b06e403d822ea457174c1d552298ba618541cb81b900ee00dc11791dd075520564348814a44f177c02481dea44b030c01c82f509624724911d1c101d1488643487aaa3b30e5c0a991cf23b2205c3d6c8090f59487e0d687550e8e115c2b18598a43b16d42db870aa31317ec8c4521b81c2056290cc5070b1510e62bd845f014a10e290bc0a3017948562b9877108a616328d5c5d12355484e8d687bca4231f9c3d2520f874216042bf83d2a41b01ec11647e7916a1f9a905c1bd008a077a904c29f1331481e7b585d11ed9481606b849a86170e2c18552038742016c05783d2858300bc8c782c106391f5646387d4a40321b437ec8bd0f611bee37e86fb0b8907760de81dc840306fc1005189837e46228ffc6ff0ab21cd28fec1310a2d46d62c080af236921ce43a8872a3ef1be409a8342a3eb18fc3b151db8af6157c2cb41738d02035c164417182e206140b947838b521e0c31751d985c2131406080eaa3ab173c0e7488f810216ec2dc85b504861f3609f802e8f9319143354027804e425a3d4c2f104d20742376c7010ec51ba637687490dd11e463ba872e8f1747a43e041cd8e3218ba014c78b111e18aa013d099039a009c7a485df00510c5e2d885ab079d009e0e681c50bc20c5c013478d8b521e0e44588b510f10c5e30991d4804f07142f091db2136171c7168035004e1f343c187bd062e47e416f9018804f073483b8e2d010a3fbc30a81c50bc2476c0da80730b8e08bc19b802708f747643e041cda13607342d985b108f63d243c890630086)) (q (ReplayFast.packedGroup 6 0x139a4f8c9f1157a14c44fa49f18a5e14f44f84bbd8a1613fc5d7852f177945fe8bf825f04ba39929cdc11909ed4a0e3789282a7331aa436d4b91826e05a2068c0d501a2068259dc6f30de22cea5c7c38f027606824f0c13b06b503ee2b480fb01e600ba4e3c9c7179627942248b90938f271c229844b171d271e4f08447138d4e5e32780af08754d660839358a6370de498d45178df2145a9cad39313c211145c75393889e11044e353918ada1cd29c7c1310a6a486a9c6c409082d07ee05581fb05254e2e07880f9005d4e2624084f2a7074e0c0a082c4a6bb193c9ae5387851a065c190538382e64e0c16353858de22d929c1c67f0a494e061468239231d4dfe15e928ea6fb108c9bdc83110e14de61ba9240a6ef0c6435e82ca81e704dc079816aa6eb0acc8fb53738fe621da9b3c10726cd4dc606582c4a6df046427a536d821e13d29b5c58b26d349f439253678aee0e2435882b306161ff444f4ae98136026457452838ed64a0a9b2d27d0b194d8e9478292880b101424087510a494d861d283a30a454d7e07b8170a6bb02bc149535b8ad2063c96153598d620c2a202c4810a4613cc2029190a6af46d491f812ca6ab10140a28526a4b3019c036918d24b200ba9a6c3fd26994d4e34a80e11e0d4bbe977882e906b1edc41a5351820e1ac4915534f828206829a6c7470e96149c9a5c19123614d263d98804a68f15242cb53458ab6165a3d8c53d0f614d0e11991b2a6830e243ff8793068603fc158831ca67f0644293533d884a108c2f4930907f54cee0f98293032e0c7a99cc481238d4cde2fd806107a14aa6118812d815e4aa206ec0dd02594cd61fd88230f114cce21f8668a66300fc91c802ea65f438476184c52159137e93e858a8307207c09886f10306137c28a532d821a04a2995c09f01791f360a187cca64708dc99153299c7a0994868532790aa21b2967c777259d4c963a992d8a6470af401752fb825e4bea990c137027200ba97dc36b25f54c7e031802ea63b2154416531b8276490a98cc7490ea21cd298bc79f11294c563ba8666a6271aec3b153118c7a108a33dc67b0ec54c3e02281e0a61b469c3df530ba53e105a97ec13b25f94c2641387b8a60f00dc0495305890214943a884f2a60708c496c8191248518ee1b5863aa60314f497fc76b0b194bf611892d90ea60d6a97dc6f3068946a62bf91a8a4d71df493552f9903a21c297bc0f501de00ba97ac489005d4bce4198880a5e321fc977c84b09d14bb609e92c2a5d7120491840fb81f605aa959c7770ac24aca974c4650cd14b9e14682930c9209023e4c4610f914b463ba92d0a5cb027421252e38e1214a2096c12d02b147d627f83b70d5f1ac408384e88c771bcc09783890a7a1dac0d2857310d621b43ff86fd11460d141a1815902b61c9c39291f500ee185433a80c10c56222c8d687e710f208b415c86af0c7621f2970c10d06394b7e2308668a5bb1c1409f82c306b94b6e05192d9846246ca96bc3b30812104a461c7b51185145e09a8516a5ab090c13a523b814648ea969c05504014a0e941858ca5a311842b08592a59f06b42b28598a59b15842cc526b835a49aa965c13d0a4d4b263788516a58f09ac8fc92c58f1618ba961c1a901ee05aa95cd2b908454b060a387090a4d4afe05280bca57b028c8d952bb8082077a95cc3ef082d4ade05192aaa56b18dc1db8424a56706cc2318598a5630edc1f552afa47201c2956c1310de211b428a52ab8c8a46ca954c64f23654a9e0d88596a54b028c03852a388c6166a950c83f10254a4e3788514a5071c9c93ec8a310d949ae2b18598a4bf20543dc525d8fa61eea92cc0f10251493643e886aa48b1e4c435523980a2014c0d0522b8306220243ac6f110e9489602081d8a4331914147520d900e21da904c7ff0685480e06b8681059547f6009801f01f947d639285d10e4d47661c99202a3ab06fc8fa51c983724972160c391058147162b991c4852306fc14851bb872249128dcc393247123460df9258919f06fc94948cd837e497a465d0fd24d523263b79218918f00cc8dd48218ba220820e6c5d1039923162be9282917b15d493e48bb8726493245bc2a9241122d60da9224915f0e5c91548a78076476244dc619241921d62ba91fc90d3062c8dc485980724722405c1b523a907260da81c8845b06e4116458d8ae61632186c38b061907c60db81f083df06dc0f743f987360fe2187c38b061d0c261c5830886830e241a04285871a0a120e7c1b5039d072e0da81ca83a306d40e842bb83760aea1d5c397075511de1ce847688ff0e7423f4479873a11e228bc5750a2d108e2bc84228f6f202c3db48079016201a3fec80b0ff91fce40587f2830721d40c1484790ea211a3d9c8750f6520ce43a8832903f21d442c480990ea207a008c80900211f9640487e48f8f20243e3479f90121e7a3c7c8690f1d219643488648f3b21a43ce484190d2210244cc89b113120c644d8830903b226c40e47d991361f6233bc8af0ced177645785dc908b22bc42247ef915e1fba425c8af1095206e457881a914722f445d4855917a2152421c8bd1085200645e88008fdb22f43f6487d918e21f23c9c8c70f25214e46388529093231c424482b918e20aa3ffc8c70ffd1fd646387f4912f225c4514863912e218a428c89710a1218645388609047) (ReplayFast.packedGroup 6 0x11ee6af83dd067608eca0c8cde8477332c5fb8c5d1abe173c19d940508f6304c8b8823b0f8247a4a1686150c2632c4a098d4c9827357c10b8c5c8477357c23d8ccb17ee31742e791710f8247a41ee942d0c2a184c1ef823b1972504c6b5423b8476102c6ba447b98260ceca028d65199608ec5fb8c5d1abe173c3b0819d0e9e062c333821722e21f143ce83dd1b3a102c208843d1b0601e404780b30b2e11a211dcc5d067611ec122823b19f2091c5f14cf984ba317223dcbf718ba357c2e7833b08f645c410393e088f731746af85cf067650143e091e924ba0f64a0d8cf905a23594a16847b282949763e091e924b92fde5fb8ccb98ba097c6654bf7a7f60cec6af8c5d0b9e4f841038bf703954fee62e82d105be0ceca0d8d0697ef317401a8d5f0f8247a45fb8c12a4bb31746af85cf1a82475c30a861324b9357ea188ddd285e31742ea93fb06764f8410381cb07220e4c02a82050bc606d4a028d5f07321ef443c941919d219d46f153fb8676506c6818c5d05a24feaa18c33b18ba0914123823b198d50be30a8613198e504c6be4bf7a85a18543098bf6a84b0a645704c5d8676509462e4bf797c6504c5fb542d8b920cec32d862b048a0934132823b17c5317663b833b280a31741ef8c6aa8571e548d783f899970cec122823b048e332aa14cda7018603a292eccab2826348a30cc61924ba48b2a13c33915254feea0c8ce884770e3c1c88393047a4fec11d5425843e4f82a11d1a70c1550861508ad8a83f1b94a0ec6cf1605506e11093e0a7d70e449f55415a82a1854a098cb0a8330e3c1c88393058e0b142db801f0409505e03b808ea82b50141ec8d4c88f7184c01e847b03a1504e1c78393282318840428242a81f185443c540d8c320fe2a05c21d241550262658596a80f172c17094069017030416e880aa80f19d464a540587220e4ca01c5fb00c20812a00d401280637343678dc0a8071b543688de2a80333fc68186cd1a0d4fee2da801d04094fde3de87c50f8246bc3ce91e907f2023c225862a991701e46454ca78cb218aa652c05707a1328603c8092993b20541d54c958d9a12f434e4c8b8f8a1e740494c87871e0e44641c0d70d020b32625cc99011d30860248bdf8bbe46523d5c0e9252a1a7234cc46501790cee1c783910f563254625833b19162f7c0198c2104464dc46438c8305aa329a19dc33b0d32322e65287610e9e3284333865b16011a666108c9518961eac34c8223190d32062e491d68d330bb4653433b994a329c1c8838f26e2320c3ab874f27ee329c2e88c8b07220e3c9b88c8301b6325462587ab0eae1d3c1af838106fa1c34397824527f632045ef86150c5e224c3ce93f10676088c16a8c8686771c342e886150c5e224444b8675193a0cec34f86992502158457f4c9d871e2bca645c391071e4dc46418c95189601143ab874f072632740f085ad047a32946408c8b02ce1cbc1bf4c9d994a0e441c7937119064fec64082450296329c30a8c8b02ce2f7c64e807727ff07349fed3170125322e6538757071e1d3c645873105b61c6c19c8af4a7f7329c64a8c4b0eae1d3c1378ca527ef1cc464582db0e362c129f8c07701254f9619c8615045d32663cc87c0992b325464193e519314fb60b4815113f54fa63018b02a3831efc8d387c123d2173c12f865b27d1202e07491c110154fa631585a10c15326665093e90f560ccc5818c990d9a329a9f3c03927cd4fa63d581c5044932563d58207071e0e44162817326e202fc64a8c21194e12c417a80390bb24f9e91181cea7c7074434e8c8d912e1f0a3d5c7ab18964f9c9f647e98e1a052c1c047aba7f2320c9138c8d27d2329c9fb8c2127e200ec26293e30cea0ae43d587e8a7f30e3c1c882c7058a16bc00b81dea7c74f8c1708c82a7ef329c1c7839126e24fb464182d5190e4fae9f58334a7eb011c8ca53f38cea1a729f8c38f072202fc06082c519054fa69f593e8a7df1d3c3ae86e4a7d34fa41c88b03066a321c1948a42a7db329c1c88ca127d62c0c19a86cf190d4fae3a7875d0dc54fa63a783910eba4f8c6418ca705aa321c3718334a7cf4f8c64193e585a20b74643812518414f8e1c78391058e0b149b885af002e30840ef8ca705ea312a9f0c39107264f7e02a81fca79f11749e753dd87121bcc43e53db831206440b4448f8b6e0f3c24753d9838206fc147448f891e13da33fc7790ccd19ee33f867aa7af1aac159832706111c9e3798726a7ab3abc84582f51e894d0e017928f2685072601c81c8a7a706c408785970e9213d29e8c6a90a061b5a233c1b308ce4f3e3be859aa79b063c2945311813a4c429e5c7490eb2199a9e4c52f0de21dac0d2930106e24da29e3c1a701364df42c753c5835605ba9e1c1470e1214929b5c76b26d51b9e3bd86e6a783027c050802ea77f1dec9db53bd827204dc98fc069263d4b360d8877725994eee09786f306854ee63b5852f0b194ede0d68596a76b1dec9a251658e96459414953b3834e113c2c753b18ff2200a9d7c80111054eb693e8728a75721bc43888ad11321b7c3a18662a75314dc29a8ba6943311342208a18a74f099412f8e0ea74b099412f8e02a74738cc12e8f4ea7433e6c12e8e6ca73f4e7c85186d122c14e7e36686d5214d4e76131825b1f3537de0aa81571bed2af63549399116621cc426858f02ee))) (q (q (ReplayFast.packedGroup 6 0x15ec2be881710221e7c31749738376003c08184d11a9a09944b94d4d8c26349c1f28d7892e7003c08184d1093a06ec2e48c3312e635cc693839d0cb6353491749738eb61d3400781030dc6134424e875f0cce06ec619839b1ad2172469885e51a6a19cc36691d70cb6222c4b988789ad3196c6af4d4f87361ef43e28815075634c46a585e50ce621e267cc41d111646bc8e54c67837617246338885111646bc8e5841d28ce317a4eac57b0afa1f143e0879d0c5f47a4049862f02961c342b749cf939e276423689d49927173c8b84c4d87b20f8ca338d5098671334a264c2b985606ea616cc4d2522317a615c3e51a6a374467c8daa8207003c0818c2d18560f640dd4c2d882206ec1ee8c3288eb1e0423a887897a74bcc212400f801e25b60dd8c3b106b0f7c081d4671859003e6ae8417106a003c21081bb0e9a1d6c3718103084225b428883df28ce354a4b6c57b0afe15f45e0857189fe2eba081c5710afa2f4c6e88dab0a2225b46b48102801f357420b8835084206ec6498d4f0b961b346d58673093a06ec6ea8dc50bd6003a6eac5e9001f003c6b4c6131b95353e2bd857f0afa37446dc85110a16140c5d64c938af615fc2be8c931ba236e424f8d68992706ec3aa874d0afa1b346d584a90a221cbc6088dca991f323c36786cd1a01323e6e886d51a1120d60dd8d7907be519c6a747178afe16042f585e919264a446a74711906a108a2f3c473077e1e02007c511073611ec4128827107e1ee4007847c8bcb15fc2c085eb0bd2323c9488d20820712a428886730b960e6c23d8825104e225c41f87b90d2e11dc23e85e50bce17a4388871702064bc26e2c57f0b02326c9488d589ad314445ce8501172932a62bf858119524a446b44db38afe15f4a274d8187ca36fa6aec1bb1b7e0f7ca338d5c993f15fc2c085eb0bd2327c9488d5c9ac7032c1654d3f84464aea675c04103c13326456887e988749c436f4be980ae483a0ddc1bb1a7e2fa46e24c118e322e820ddc1bb182236ca15ac6130a220fd20ddcde11bce17441cf82b51b02184c1cd94550afe15f4902842119d6310c0dd867501820b84664849d099637544109467114222946b191af10f248841de91a301d133262bf857d092a494400b85af232930466e2945509ba519c6b14be9a8ce0f5c6b14421899e513215ad463199210846d982b518865134267849d099a34fc6ea8de70bae304401b83ab102247a46f0833b84b20cea15acde1182200cca318cc900ee096430a82b51a7e103c6ea815301261e7c44a81cd1bcd0ad660880330afe15f41d184211b66481467580c10b020e5c15a8409004a125424e8de7245e0b841e0cbe9102d0ad62e9839728c6332430a8c11006601dc2bf857d074610846d9920519d603040dc94550b6a16f4928849b093a007c9179229241e203440b8d630f021eb41e080e9056a21e250fc57b0afa287c5d08531174d51ae1ae8380a8d30ccc37554638afa1604270c0850c421022210d45528c6371220fc4e309c2108420f922aa8cf15fc2c09442a8c71374a3154658afe15f4a2554639ac651862bf857d0b020f2c1e685b5003a1022676c03d19d9517e0749295a52a1a7aa2ec2651abd516e3aa874d0e5d51663af874d0ccd515e1bd8734a8ab15fca2a874d0eb6371428586e316b951562bd857f16b14ebe37c93af26e9514e0bb858ea8a315fc2be86710ce63004a27c0cd093551362bf857d019a1252a25c3a52409512617a81cea88f2fd49488be0a88b15fc2c083d917ea510e02b83cca8831dac394543f8eee15949db543d943e286e2978a1a9abf184c2e98d5ea4d71184935543b837e06f411248c98ae614e434588c9287349c436d54378ef21baa376c7750dd94846196831e8577030433a82e101d2484415d543584d62162a19c801068550c62d2847ca7ef01e430993f6a80b099ca02542f81d646fc3cd542da38647e2a0dc7590cc9329e3c68ca6a8330bc413381d0a82b0d1c120540585de05448e181d0a61b4c348b853fb8e1a46729fcc079011d472e03c861307f1335e1798cd702a2229491091ca845f185412c822e8f970c4410147858f961e129cdc31105914976361939aa33b01e4309919d07f1488e11b814306a947b628783fa9b3b0e3c1be4d83995609fc11d41e7847606dc1c7839303d2079c3dd87810c1a01cc1214d658182038a609cc1303a1336e30a862e993b08ec0db87570e9e0e441c9871b0e622b343c181e915e1306644b889097ff0b842eb803b17fe205c1d54bff81822fa63d680e897c732744524bdb8a2211f25ebcbff17b630641c78391058a0b1c2de8393004a090c665823b17d22f5c5f1827f05da0e4c5644be9a7f2088c5f4469d8d3a4a540754bff97fe176c2ec8d4697ff30645f78ccb17ae321c5ff803d1aca336a6b5c6150c553596104823a9abf0eac6a6d1ef0c5533e625683aa99db304c8b84cdb85ea336c0e74cdf804a0b1266dc4b10186488a66bc4b10ce647b2665c38f07224dc265cc27f055532c6367869c98bb12bc1d54c13993a1f125f3c26b22e10cee30a81cc84770ceca0c823a88f701e428883fa847708ec6af833b280a335c23d83d919a911ee5f3823b182611ec62e8d5f0b9e332c205917119da336c3e0865b0c2600a25f3c23b18ba00d45f3447b84760ceca02847b2832335a5fbc78b0c55) (ReplayFast.packedGroup 6 0x14dc5104b1787be16e24e7c5af03bd25ce2bf85811859259606580fc92bf110458b48a183a2038e3e2922101c516e64af85b919522594a3388a092cb15fc2be86730cea25949028972914322844e78c5f19520bd401c85cb042e073c3e18897192a37124e7cc9112be16ac4e3c21f2575257e3a6875b17d2271c4b989cf12be2eac62f810319521b94176941c9757271c4b989cf12be2eac1758ca89757271c4b989cf1755271e5f48c9100aa066c3ad82b1138e257c18e8203043e317c1688bab9952257c3a6875b283d271e5f48c91106a271c65482e105624a2c6e28b030d9a32a25ccca7b0882299a556c01f059125ce2bf858112e5275610e9226939f519c648822100aa1f2a4e3c12512d925fe01c80e89143001c450497399b24a4464249658afe160464b92911aa5257e2bf858119f64a4464448a18afe1604a2348358442494a332c1bb0bcf0f7c1ec8d348207040c00381bb17b2179c60e81bb0cca2fd46198c010e9a15fc3ad86e3180e1b3426e84a31735199660b81bb183a16042bf929117c2179c2e48c3318020e7402294510cca20d4450895f0d2e1b34603495f8af615f4386871b0ade059c5f648358bd606dc2e488790bca184c3c4cbe528c62fea332c4ad17be2fca2f3c4d1288a2fca2f2c1b90b92503a081c7550e9a1cbc0038103183a302c38c8c168bc70b241ae410392da001c0dd875f0e9a199c2f181031815178e2be85e3178d040e2f1857b179a040c29680f71755178e32d8c168207040c51945859b0e14446db44218bc628ca004c53112fd001e0038c3b000e20d40dd40078bce0024003946303761614627866518e6179462d842118d231bc92b8c7f0b921b34339833b18321e62332c40f18b617961f28c6e8b0b06ec2f385c9000e518c2c2866518661e242f281bb0bce001c2c2866507ca257a3c4c95f07ca1e224afcc3312be36ac3398dd08f1330cc3c48d3092bf30cc2e4946312be179665785e51a6206e412c8615073a329c2068d2a92bf518c6608397186617240dc86151b563744256922f101a21e42f585e91b8919962c294630cca32bca3181bb07b2518465947998e321a5a332c58503761e643388db312be19946e847998b0a06ec3cc946112c91e663cc85eb0bd20f946e247998b921e646c049659a6a0f7c6904799806e0e5c30a8259037221ec43c87830f3220349f8853f245d257e30a81b90b92257c1cb8717193e36bc256867324be48ba4afc61504b206e42e48d310bca34e41ce87190ce61e0a38bc397097e0cec8f7922e8ccb0f946a5458583761d343ad85df0e2e1344371895f1ba216146478223241516166ed840b03761d7c3a6857b0cca369432c85851795257e3ad874d0e2e1b8c3aa84d10e5e518c0dd857b12be331466087190d9a2f3c20585851979257e38b84d10bbe10840dd89650d9a257c6d549658eb61d34371875509a21cbc0dd875f0cce102c0cf857b031a160405e89c71b321c6432d8bd092bf19cc1ce861504b206e42e486cd191e36fca058719193617ac3c147178bbe01148ca45e78376179c003462f840e489a2f3d4611ace0f7c6e545e3978e040e2988bcc801f09ac1288ccc801306ec02587c123d209742e7800728c60024611800f188d0026a3181c504ea1d7c3a686670376012c3e091e90f8a20543ce825d006a173c00485e31bb23334a0b80b51b42102c0818dcb09660eaa2f1c57b0afa196c8eb862d157e2ae430a852f1989040e6a28caf001f18548eb40098ebe1d3433381bb00961f1440a8217006a173c6198009093a13441d58d4b1a8a34d436691c08013103c2068c4d001234c2003c1bb001e040c003803504ba012c3e2879d0bc6361c03c808f016a36842088d4507ca372a2f1c1bb036a173c01a825d00961efc8d382170cb6178c38b8d8b0c161b346bc45e38c2601e461989d5093a13446a744738f8e012e01a85cf04ba4792003c00f0206001c0254009833e063469580bd0cc2178a003c1bb0ebe1d343338037006230cc23980071a62519c2088d5307ba363a003c19f031a001c268862f082202f42f38d94800f172401b8009000e349c2f2861304ca475c44588790f1319cc6a5462f89a218bca3383df18bd18be0188bde8bcf19642f1c0b50afe15f44e7447398fa3514237c4d117bd012e0078103186606ec3af874d0eb6012c23786671b6e372c37186cd09460f946a284d108222ea43308da088e32cd41508ad288df37ac025c103001e06ec3af874d0cce25cc025849d09a2362c6a5865b28b9012e6198aad08de196c025446f8c2617242bd858104ca475c449879d27f202cc05a84691b1d012e3098079073617242bd857f0afa09948eb862f1116224c8f491af0f3a472c1fd93f9012602d40a5856f0e1a11bc1d5895f173211c423985e70f061e242f185e50096483c2088d5088df17242bf846d08de25943c185eb0bd232a2556cc330afe15f46b9865b24d925ce3af874d0cce06ec2e4800f020630cc4b98265185635cc38b8c63073a19cc32d8c670822349c2568aad0756257c406881110f247a430a862d196e1c6c1378d1098cf067c2bf818d0afa35bc05e80b5139d30ae0dd85c9186618bc615804708222f7c6334c2b8c2601e41cd875f0e9a199c0dd85c90afe30ac69885e50ce6196c8eb888b235e21e41fd895f08da2592317c61300f2)) (q (ReplayFast.packedGroup 6 0x3c9c1128fdb1ee248bc5518c7504fa0a84328845b131d31d663c8c750c662a0c0f98a910d5621fc45683d70dad48be3a587590dd53c9e9368a3927f2083c14f87951e3e46b47dc8cd91e4d3d560f98d8e97231d2c3a98731154a1d2c3ac86e51eaa1c6c8528aa317222a1c193821f1b1e2a427aacaa5245e43aa04ac7530e961cc47aa92b52559024635586de800702540018090a56b098c552871b1f394ab67aa8f5ca53b051c29452918546297a941c98f24db0aa451c4f558ea61d2c39882231ea9497e938858e9eab2e4462ec26504c6390a5c8d0370bbe16bc2e38aa1154a28e432f82a9131e3d5438f871b22ba44fc94e8f0b081a00ec737912f27f205443cf89ed102e06ac2b485571722317424c914c9eab43ac8578ec7219e1c6401d91cf21c6205c206879f1c864fe4863489983ae43a444c8f5524af1d643a586e515464e7c8ab489983ae22641118f9aa4a3028c146522f95461a345434f5584c239b244cc1d7244a3e6a166c8711132198a0ebc1d7059a402c3a9874b0e623d52908c28904493d563ac874b0dca098c132865b1c8e2dc45b7868d1601075e908874b059a1d6437281d71ebe3d3c7cf824904361b3c7948a6116de0894144922e83af1d643a586e50ea61cc40eb8f5527d20dbc3018b72a04f2b241b78ae483af1d643a586e50b6216bc3a990ed20ae1b3c10d8a6103ae2c0c16a82ed204e3b240658d6305920454017814306b608e45b7922f85362b8a908c2cd0eb21d2c3728aa10c062a8a907ca8724172a4c1b28aa4a40b2a8451c860515453e5e34a8693158d3c8e1ec8e38859b0b34791822323ae3e5a8f9c057079d3e5e3308aa093eb034c16442cd859a27d4791822323ad3d565b8836f16012b163278d1093eb3c8c805822313ea10447aa49f5958a088c70887530e961cd47cb81571f3e1c744fa812502e147be2158d109eab3dac1ec8fdb1ee52b163a9874b23de196c1118f551ea610443988f611eb61c645624f55a3e610ac7aa51f3862e3d561ec8f54a3df088c7af4f239e4648948ebd1d704c6098470851d79c0a09947af4fdb88560c5a7dcc5ad0b56475a791c7530e963f6c7dc92251472084479087310cb62b1438d8f22a06f01140ec4fb99fb648947dc4fdb9fb6489480585ad0b56015496987cb051240dc79d94271e513fde00680929fb716ac9128f5f1c0a4b4c13e82891e4a185466c919919013f6606082b89f733d7c788865b042228ea556c311155a1f2a166c2cd1f723f6c1318fd89fb7402c7ecc2231f013ee61118f56859b0b34994826304c2397a166c2cd0ea61d2c7fb82111fb23ee432d87311fb53fde51d865b21a23e048a081d9146e01141798eec859b16b42d582cd1fee475e1448201003a08fa166c5ad23ae40dc16651d78ea61d7c3a5831111a140de3a9835706b20a2454ac081047d0b362d682cd23ae2a54144823c952b2a54805c65b15412a5681b900b067247bc54a51d79eae01048eb4fdb958a1c6c7ed51ef8cb6509c81b42cd8b5e16ac18887cb003e0b328f2c13701b1475e0ec8f569fef3fdc131824920153fde868824d1fed472601a942c8c330e6c30c51c3a7b24d0a55ec5011579470612c91c8858317041604cb18b9632c28c5c5d523e51e662e8879898bb00ec62e5165806a5012464c7671191335e2e88cd69d3f085c8e04deb8a5e4a0a405c0391015379e22493c69bc34e9c9d04ddb8a7e4d4a3d8c3650f6123469f088d0993f069464f4c138bb6304a5f3c03517cd2f8601c8be097b712ac5ed46ed871e1bb26ecc1b52869375601b83aa9b97174c06448858b9222126e2c25727c936fe29893a89b5f02ac8b24dab86ea4bf26d0c5670e5d366622192b49ad314d49564cd984b235a208ac11519b1363e08692109b170dac9dd4d87834a4c026c0c397245d226e0dc889a90b306d442c459988ae1662081c0db0205328e2be918a962f2c5c6514d79830a064405e4d73838607041bf8d6f870a04ec1ae4d6980ee18541164d67808a354e0b380fc9a9f031c07e4d4d8d864dba464c507119134e62a98d3886171aac1854d4b8b1a35169bd84249a731204698c13d0a4934ae02f83cc971b063c0c3816a891f007c089848e938b2714695844508a22e32695c9c51386110c4ef461b8c3610224e2c44f089a11044e24d278ad2155c24c4d118be60f3a67dc05b034133660fc831e999b11145a14cc5998a3a8416b8e82998b0bbc16c8f36998317ac0f74cbd997a0b7417a9038997b3bbc16f8e9e996f32dc16f82dd1dc132de74e82f5206132ce659904705ea3a8a659c2df05ba3c2a657c23b041a082c6814ca98cf60b2a653c581014a068264fc5310b1530ae2808c2a9937218441e4c978ae615dc5da4c9585660be2648c6470b8916662a483fd269a16640c281890a4e1d4c8d84c898136112c642c6370849304e01e8c1298e71d2c3a9872e98cf1dcc3714c4d835e2314626931e98bf04bc1b1876f034a14c42c5886f10d621b445687ff0dfa1b848fb82e102b131362be934e988f06940ac4c33834e11249dc4c2d834a056a615c76f27310ae633a82b898470bd41708c5097b7030c5ed4a6b94d614045364c0b915a1b6a5fdc35f02d12fce01c91c3039d2fb6a1e8a1c97d32f740a98c7297cb21244544be185d2073a5ecc21f00e12c5e58b8c9a97571444a18847a9443) (q (ReplayFast.packedGroup 6 0x4145504711889a2652082c105255a193c12e825f038a0fb62d591f31ee6395a0ebc03d039d041608285ab1132193c8f982070b8e22748008e5d17ce1ef43e0919723d2196c44c864f25722a5c13e8207075a40143888fe51fae11a40eb83eca00b446c894840b0822445c89286130399397632d88990c9e4ae472e8e6f08d2104492b92f91cd1400632d88990c9e4ae454b827d040e0a2480292131cba400472a5005a012400c800c46908220edc9e98a9a913b07142f045a79caa0f5c73143eda4ae2a92082c5ab1132193c8f985c7020a0e9c1f683ad1132193c54b82071532169c8cb87bd28fa4bc22d3c221113209f410385a687db226432792b90e9618cc3ac86e515461db4301939f0cc60fb4115c809113904162d588990c9e47cc95c8a9704fa081c0e285c7045600d48b887bd020a465c11285a78b4e449c7f1871187760ee40f745a78c064bc2115ce5f1fb64a0a082c8990c9e4ae454b827d040e18cc02a81f3051234445489283006a45c411581050f7908ae807900107b24012082d1ad006a45c43e2879d071615e40da889b00ee08ac9f89417045a04bc0d1809b0b4e1c4408081050f014a0e73692831ca151f60e591710d2600d4738521397ce484c66c5477952e51dc54d547b889e51e63b79192a8ef0edc64453818362166a8c9c1a70a16163c8c980b6a573114422189909c3321cc41985870b1e14ac0bc92b894ef034c9c04a3b8fbe1efc8b8481d812a28ec1048e19012a28ec7938aa1042e4ad43278a9701462e6454f84470ee218cc0318d1128de4a8c54d84ff2562206440e882b10e210940bc858e9477025451d8a7704be28e2a37c75926d93ee62b492c2947750c495a8a3a94ef3c9c04a864f014628e48c0825d04b63ee4805946f14ee2e660d98463017929de53387611732397c7ed80bb1cae0edc8d48a76a8df096c8c08fb904ba193c52a900b01461d842218e5f1fb602ec72b83b723522962a0bc0351932505aa30c0350006326664c9170a3a7474c1fd541d807245c270cc25f230209747dc8e18a6ff0ed427a528387b2395a940c12f24230384940425b84b6097c12e8e449e630bd4798517d8cb61b62798c4c518253c9e9449283154138263b587b0958b0f3c055828c822351440308ac4812b45f40378f27012a38248be811104964844956411180de0442434d2171e6104463ac874b0dca087c02092ad20160444a30941d28dd04462d885af0eb221a418f937f02220c6aa30d47728c22c02a37cb6f28de009aa3bc2a728e251d64d28327134151ce15389b0a8e30a9c4dd517d9c123c9c3a58759244a37849a986e522fa1b3c7ba546fa84a4e7c36682651c6151b610d820f1e3d51865b78327164950763a9874b054e26944d089bb064e50943468693283a26f2a12ce3504ca429a9a9d3a51e9d4ab6a1282a705362662948d0212112196c8434f8180ba080a7baca61054a2dba125cf8104953826a30806f1c113cc695680bc9cf73dd473d82e11e6138267938e091fb62e449484e099c123c9a7b5d203064138262d58e089c0f381c7b54e0997224d4ca12864f1bc2382c1ee91f31c11381e1328e06a8c33c9c5c894611fb64a467048f739bc20f7c8bf4e099c1209947b95289a5224a241538984a8c3518479394310c9e2e44a1880a326a602f470581b3289d51865c8935325223c9aa2ec76f18855156242802ea86350c414d82a5147d50c6a188a5ea8a30184100544f968a11045b4424b9e52092c70854478fda1fda7c0c265049a37fa705cf8104ca382aa1ec68d28795116349943da872163aa1ac6ab1191402e0c8900b05191fce3f9889ea7030d24165537fa6fe065c9c0537f8ec21d7c3ac81a126fe0c82a12d425137150c614b8ae0a5234a44944898aa85b44fc32d9140a84f196c87c541d9b4226c2776d41d1dd9495e3a9874b24ad507e89b865b22715076330865f1e113bb6776865b1dd5503e3b3868d0db53c9e7938aa0a80b3e3c1088f1aa3bb1d2c8ee53e980aa014c19053e59f060b5479a53c78d1a4672088c11105954eee9a78aa2a74320cc4595353a742197c9a953a19f3619847c04f279e4e4e829d4c42b00c20f3a9d0d3a10cbe196c7bf85e11f3a10441d681d718e62a929d0cf9b0cc23e047ed8f7307be3e429b7c69315314d4e32d8f7ea65301bc44c52f98e322a92951ca97076e2a6a936d2f90b1d47760d992a291632074458500b869602049734f279e4e2a827f8c74b0eb21b8a793cb911e4e402c93687590e961b942ef875315462a1c7f891dd265242928eed2831b1e4d3a7f8ca87113209f43ac874b0dca2a8c94181f305124d3c85290651fe238c43498cd923ba36029a7c32715214d363b0875f05920b1c1a480cf03414d0e8ac8efd05c240fa994c6930d1a2a646d08aa4a603069462152fd876e13a2978c33315454ad651c829f1505402e8058f26a4af15843974f279e4e2e4492b52ad814a1942793cb911e4d49b6020806f03b13c9e3ac874b0dca2a8c9cf802718eb1b3c8ad4c5d8df24932558ca8915621a345574b918446489244cca830542263a32ec0d10935075e5438695153102560eb889918ba075c44c8095172219745504c438a161c4e621858e8cbb3d743a580950ea619743988aa48cbb3d3432f8f7f0cba16b42d587130e3e1c6c7ca8411081a3da47078f77006e) (ReplayFast.packedGroup 6 0x76e3228aa10c8a3c9c8ee81db1fe22a8a0edc64f14722a5c54f860704fa2a1404a864d061a0f2c54d92a30dbe08540ed8f708dbf1aa4285877118861b7c0bc88b310663662186ca39153e142c3b8860704fa2a14a5386451e4e06bc05187610ebe043c8d494a315220ca43558091188622a40bb81a50fea27b41868b8f0272078c97354a3821e191479394a31a99529e3228f27292219243268095294b24042e254a38c921934327875902220f3c9288321003a0afc12044e78d62041c3a9875910961fe427354a185e63e4aa4fc2e11e6d47ee8fd9096a93b1be409a8514956b526c56084ff1569526e285850315652aa6554850309f62aba554caa90a122ad2424c84911521b7aa4cce9104123a1aa4bc4452927026c7eb5491838206fc92854058a56136239ed405042e1cf2273c4e726b211ac15886828e7b08247ef46e1890648c236ec6e10e7a1b72a42c3b51a954bbea428ae4848f4ba497c4095812a4ba404a8645048e4bbc96f9439936e0a6456f52ef812a091c96f8a9e852f140c7eb4247812a1914977824705460a5a123c09525d2091a978c13d0931091e9778247012a19143a5875925e250e414c9469137550e63a5875928d22b8a14bd2e9052d4ea61db8d4aa5df091c04a8645154634e4977937fa5d2263a98dc3b5076e2af269cc74b0eb251a23edc44115ad091e04a92e90fb6091c04a864515920a644d04abda6da2a6a3f8c13d02d51f6e1238a868ddf1a2c3924247848e0254322820725de524c14b4247a926091a124c10f26fd091e69c876f012a190c32287530e9618cc3ac92f10dde0a644d7809d0a16110455e89bd1b4226c434985590fb61fc445993a906460c9c4d28d8f25c2078c1588285044e0924123822905fa26ac070931b12f14ea69d486db0d5626922acc8731066161c93793110a5a25e41f7855913694ea61968026957b0a644d7809d0ede1d843a9875f0c661d64346836f157a0c8c19389a5021a363c08a81e3275214ac29e852f12f226d40d4813d26aa02c40d053a98b0e21ac43687d511460a141269440957b1a343b793530a5614f429792cb12f226d44d98d3108d62af29a9c68d0ede524247ec1a512f11bbe04a864525e234e499980950ede1b1c32185af0b561d4c3a586330eb21bbc3348da111fa0c8c9dd8a97131e363c97081a70a164ea46f3858f07de21ac41592e5076e2a6c92e920301ae12640a390278aaa149a47ec6ef0ea61d2c04a86431b42171c3b786330eb22a5c4c788fd153202740d3850b0d26409a377c76f0d8e025432185c70c661d649a9832327762a5c4c78aa511fa363c9708115013a069c346850b03c60ac46888de70b1e21bc43587d510560a1497283b9076e2a6c92e846b24060cdc30c86ef0d4a19da9a9c0950c86171c3b786330eb22a5c4c78aa511fa02740d3868d0a16409e6f3858f10de21ac45687d510561b6c61592e50d561a943538a9b076a2a4492e832d1b1e4b8490181e3066e18641424d39812a4ba4a4b876f012a190c32285af0b561d4c3a586330eb24bc49998d390cd23684285902706460c9c56b8999159e026c6f393b31b1e4b841f7886b275220ac21283b715b6464c92e808d01ae27dc2ac8498a04f142c3b78ad713322b6404d93b3204e1a4c437886b065a22b441586e1084a0f648c9826504ba46049a950278a161dbc9d98ad9159e21bc3498c0a9a731dbc3a986330eb250e469c832715ae2664567809b0a164ecc08a886b1a2220ac21283b71a9a2b6a69cc76f133252648138ae50d1a142c9d9886f291e22b429c852f18562b6469c8adca8731dbc191832d13322b94567868d0a164ecc3559438a9331dbc8138ae513ee1a3428593b30a7a523aa4bc0950c8a2a0a7b9c8ad1ee5482645c81752411525635580910566310c45481770fea0c2aa49d2e9012929ce349868d14e54c063b79300a923523c2c3499188822642a47c86f10da22b445186db0e7e48f295cd2b90b1108fe03e823ea23344dc87a83d922315236294818f09ed522e04e8fd7820e3f5a605c6ab181552263788131290f1c944618158a90b2b8c3458ad8a9071a5458151178d1a1a2c5234d399a722b6a7ebc3b70d62445a78ccf191efe08247eb4f19842e084478c51818bbe4452125d18104954b2e29e85390a5e25e44d88d39136915662ac92caa013402436d5481868e08f2a3fc6ab27b951f63b7858ea75f009400f80b0a75b09fc1a052f9a5de4bc414bc98f052e2662978c98525df4bbc151829d15054bbe51c8299147d49fe08c832089bf137ca2052138ede1a3429e8d8706e24eb2800c38b275d3cd693f858c94ff1dbc53f4cb3996640049098f9c997b32f47c18e7f05c23cd295cd20118594ad602b8436a4270b8417a8f38820b113408251298a92164a892c1850a49445e97784248cc717ac305422b88861db430185030cc608ac958500f8ab62a6276eced31dba0f6477e4a85889a2a143278443154d402645188aaa00b1dc42c7500199663a1a73dc6f926cd32de65b8e7a820b180c0824f738d261b6a72bc55d0b2d22660bf8424903b4ab444c8aa087db50c495a8aa0820b142c08242cd88862d0a082c771059a163a04ac5b3012a01bc40e4095812a20741f6864f255a04121f6c095038a395c12f825d07d9397608c831e9caf0254082881c913b1f043f082aa820b))))) (q (q (q (ReplayFast.packedGroup 6 0x8f403792ad0eb23d545b78b2513724ab43278b45013618cc8bd8445052e2d6a8bdc7591a724db27fec4fb16a53f5e5ae8509169534e62f991f29947493c1024bb9a6da1f6e28584ff17711f5e3b787fb10e634e211ec1db0eb2191411e87db2936302c7eb8d8f065a025431f86410eb2043418e86df05620c6c32281db0c861d4c3a586330fae24544cc8ad715b61714222809b0d52140c1db82bf084a2b24569882f105a0d84425880125fa47dc0bd8add06861bcc572854b19460df439947d78eb2043418e831b03b602543eb8ffc9faf302c32286430c663f5c4cc8acf15ae2b6c222809b052d3f5e0d886430e9618cc14c89af134a26cc04e85031fae10fc2cd4f73887e4b326a2c955126224f449b88ef125e1d9c34585790d524c6a3edc467047b19140ed80950eb208f4037949b0fb6363c19687d7287219144cc864315ae112404d876f0c7e190404a863324162b6c28593b3076e35123ebc63f0c821d6497086df0562078c32187610ea61d7c3198299135e237404e91d5057e26844d5836104520a143eb880123ee0cfc4da812f194625e270dc48b09ed15663558643135e0274320863f11ba236c2e2876f0ae60e343a986330eb2142c2208a931366043c88e89b10ab2220437c89b5296a122c4bc84f7034a14eca4247db83b6025470d86452872142c3b786450c8618cc4cc8ac9159e1f6c9d983270d5644744378f7315b1386e0ed8095053226dc4d089a50d560c9c3b78643135e1d4c319850b08822a4c4d9911d13621a4c2ac88b30db508f631f86410c8a076c04a875900de526ca62943b26fe4b847fe89150b8a0afc11e837f22f6386a7fec63f0c8219140ed8095053226f446e89a10b8a0dbc34682bf047a0dfc4d582291ff94dfe32281db012a524c9bf8ac9064e2b3aa49c64303b60a644db89bd135e26844d2836f064e524aa62c32d0646076c04a94c526ff1914a1c937f0c8618cc88e850b0fb5531619683230c86076c14c89b7137a26bc4d089a506de524e3a986330a1611045499353259626ca3edc99915ae2b3ca4987db15bd530e12f8ffaa9831bcc9b38b58a927524c56d537f93322b94567937f15b152fe2978adca97b0b2c19054bb8a16529aa5cc1190dbe0c82a5bc9fb0d26282294ec3a5074624fc94e892ea9631b3c8aa54af8a9e1482a55c1872955461e8c38726a9372b8c14c89baa74b0ed427b4c5d8ae6317464f48c38de214dc09888c2a74749342c753878a6204c48e2537f834e50d211ec61d04794dee2a493c2a69f097c1268f24a6534e949d152e78ea61d2c3984d398b0e14ac63948f992920a9447c4247838206fc0e1938683b7076c69c8246a4171d6408a84ed0232344436f84f685f311041db920b0b1d076e55182f90e96076c424c1b12689076e99492e903b50c3642492e683b74ca43208643012a0be488e87590c7e0c340ed8633153e2a6c3b7920915062a5c4c783b722d6482e9bd92e4a413113c4c8511d8c82190c3ac86e1021e242427a9277004300841e74a93813a11047eb430d8a16526c370830c85f32a8c17c806f15250be6994911d05f14776230859aa23b190c54c8a870d26302c32083cb152e2a6c4c783b7088a118488e4c0b8c82190c3ac91dc95270be499481db08ce4be217ccaa31532142454f8a8705f24ca454c86410c7e02543ac8c0b06464d3c18d92e112020ac42e282bf29662a4c3498aa5241614e4379923d24124daa605c24726522a6417c80950d261dbc3218a9718162a4435586db116621cc9bf916b834e11242c74c0b91fe190431f89010b8a1d64086832d063a0afca5994b0848f4ca40ed824685f34ca454c81db012a52dc54386410c7e1d4c3ac82f906464d3c970831b022a24044f68d8f0b8a52bc8b59211025e2a4a17cc2f913da1a4c3b78c0b24dd0be6320863f0ea61d64086832d063a0c6c15889ed0d261dbc070926f10de24043f785c5295e0be2a5bca870ede1a4ca5b8a3913da49bca5c8c0b90de302c54854b98d261dbc31f81db012a1d4c070926f10de23fc48087ef115a49dc36e94af042e0bfaa5bc32b14714ca69948aa08ca316dc2de865091870564461923ca96b122c65154b38ada31caa57c35f06c652bc54954b186fe482c82c54af857e2a561ab8a9506b152b63a9874b1b4152ae0cb80bca953120c27954878a7e521aa53c767294d51062c5936b10de21b439f88ad11461b5c32d9440a653076c329932907d94f5e159886f10d61fe43ff93d704fe0cfaa53c1a526dd529609783632435528e0d580a5291f116c05e54778ad205c218dc1bf03860c6aa34d2710db94dbe1b8853d0d1a523c2c5531ba7ba1bcc1b5900f91721c92648c5771ad21bc442a8882950b02746cc49938c9632420edc64503b62a82373c4451fad192648485c483b7192454281db0eb20ccc373490b86e227b2324c1db00de2a143a5864903622a8c2cb8509201d19260ed86490c9a193c04a875912162a8c7aa8993150d47768f9936c93272a44355876d0c062a5c9a780911166213441991dd25ce264c370936f22b14b9e08392fca3bb51dc1248c88950b2a7c542806f03b52a160ed874b0eb22a14285946915452a163278a970ee21d644c793b310d620ac98d8c88921723fca52411789e613bc08b83ce92130e941d084ee8dbf070c1d286810b890c36484890b0b89) (ReplayFast.packedGroup 6 0x1fcc810c10d20034bb430ec7610ebe187412194dd00fa06823fec3890d560c9c159889f0ffa201c0bdc30b02f60d0a3d9d4ff29e60e0413b84712a4e089c3d949e180de45bc1158ffd0ca254c480046518ea61d7c3ac81a902760dd44f0816906b208dc07a80ef25ee46343288b8ea00301bc365916f04561d64810900127af0434970811525da4b2e15f8ffd068e4c8c0e9827aa00301bc92594d929e6069c3f9832720014086037924b29b21b2ca7981a706464006a7595108d9701bca6c822b2a5e4b2c4de93910e961d4c365852b0e5d1b2e037924b134226ac4bc953313720d8c0979211136223f41c4876f0ae618cc3ac900125c20ac48109529136a47dc37c8805100e227c43986cb0b1540863a9874b2042163443587ff23ee26d42a8872ea00326e44cc89a124961dbc2b994750fe61aac9eb90010b1a26d432f8551213d54ce4d5897906c604bc90889b10ede15cc319832d0fe61aac8009441aa5226d2976d4e304e94b2e03789ab13425364925944106ca1bcc96588b9247a14ac29c852f13624bb44da52cb934226ac96586f306ca1dbc2b987530c661d643ff93dd0d521aac4d987f3021e4b8408a82b1240647dc1a184f7136a04ac68884310a514b2e37983650ede15cc3a9863306460cb43f986ab26ce4f744d988b9259648f2a97c06f134245bc1158ffd0ec21d4c3af87592a5e26f4a2081a902760dd44f0816906b208dc07a80ef231a4bdc0d0865180b202b46c7865105915106925868d29b21dbc47e89790a7a0dc44dc94eb288154be3a5822b0ea654baa98c7530e9654be1bb8730985b069c285858a8f675364a81853d08e24bec097880510e61ecc6c380b5185954b6345952b8a0e14e49b5527da4fa48f2a94c55118e553f60ea827aa2d70edc281916b27314e860e081bd04e14cf64de83711341464e3ac84f2a2d74e8497246178ede45ac435882b084a21bc4568de70ae61aac048887d0db617a430b86870d221ee41dd9193011602243c7933d02024e1aa46c633084a108c1da83ef291953dea088274a7230dec3a9874b272150cea1987f6a30f461c97d47f3a9fa269214bc68d0ece0e2c355829705661bcc1b287f2852f0a5c5974cd396be140ca7b47f399a61fcc17b429795a6026414b552786c60d9450a4297852e2caaa7cd4f90a062beaa92c365166d2b9e04d809915cd230e1b888c2aa47198432f91609cf70c9c3b682a115ba39ec5695521a24645641ec910caa3f0bbc7774aeb85422baaa10d42116a1547684386cd2115546e841913b0d9e44daa8ccb05064e2ca2598c6f1166151fe577947f15e5545e5aa86e116bd54565728ac906ca2b4a9b7c8fd0ede26f44bc936f1341544e1b28b349947089402a8ca2aa231dbca81936f29fd543e1128067040954361c6887d164e1ac45ae47138ede1aa42808712aa17035c24c55098a961cba7bac9bb133226bc4db89b3013a11043b78f74a9f353e457754fda9fa2c92a3ad475137553de5948ae5169253dc5af550783621d2c22b859aaa0b21f438786d6aa072844a80c2a113ed53fe5b882a115c953f61508acea9f71dac6a549d18d1a1a4c4e84c43834e310aa7ccac915ee53dc57d4c438ede113c62154f7813a1b9a472c8e311ca49daa7ac76d137153ce58082a1159153c64d884fd136553bea7789b2a9b353644db54ef95b60a845ad54d9a9b22da288ec50b0a12140c5a7911d16b153b628284ff16a644745ae54eba49653aca76850b16d153b6150850b15bd53ae28589b6a49726ec9258b6ea9b30a8456f54c78a9e126c26b49c393860edc4e942c18eb20b0418e94d924ed4a2613b8ffd0ea6531c94482c3005d2bb61508aeca91b1d4c3ac948ca57304bc95c54e98ece2db28f8d06d23e2425aa73c3a3073e515e2328412a0871d9c3d84f039e063e5416e90428acb1d4c3a5856528ad539611b8086a9c7088c10f831ea9c30d1419f873f05aa1b5aa6fc31d04420c82a6ec081298d49b693683eaa9b72bcc57e89fb07123172a6cc02d05955216868865b219d3cee74482e11e754c8e9919485298d535e57d8af315fa22f457c54d5814a10daa69cb01166a0d8c50854d18ede2da2a67c53116c93a9616f8ea4a99b426432d9096a9971214279541fa83e198432f9156a9930dc45b954c78c3a090aa62c1b30b35524e00a81d325a9521601282caa8a717cc1e553a785b240729bfd0591d520b84809531b80c23442160c11505814ab613a827b06ea090a7fec1c1037a09d27ebcfd70a063ff2511c4ff14454a2613b83590485482e3a9926099471d843a9875f0e96328a7bac6a9076e1094417882b109621aca2992fc847b226458d422b845608f40ed8f750c8a4a224c3c9890882261a8eac0d306920b128bdc05b079d3dd611e822b25f1226635483b7113213a2152d2e907d908ae11582a51773028c5cc44678c12297a152c23d07da119c115c095047a2ee432981db054a01a40ee917b0c9e028ca488f7511f2295452e8603274e06bc3b08633020a08ac0d28a5913d24ef48d4517b847a194c1f64bb9847a0254974806900c607748bd864f1a221d6411e81db1eea297c5808b690c12071c5dc8f8ea2f708f41f6430d94fa13fc53c423d83b608f403792ad0eb23d548ea82a728e2269415389a1064e1aac3b692ad0c9e26bc8bd86031366140c18651d583b6)) (q (ReplayFast.packedGroup 6 0x2dac9c98b73168e2ba40d3876b0a9a464c0b9872906ea284c3d8c53d0492352a394c22b045e2dcc581894d0c8218fc7fe87610ea61d7c3ac94fd04f60d642e281d3030a064409d81470dc2284c6a7856f1bb62d4a2a6c2ff045e190c574806f16e608ac5b593930ea62b8c5ae8b27071a041c3d88729064615340b9835906ba09bc651454d85fe01bc5b58b73045608bc321939316ba2ba4571838d164e041c3d8894d0a9a0dd411786410c7e08ac7fe94fd04f609dc2e281d3046e019c944454d95c601bc5b58b730ed615cc32193930ea618cc509854d1b0e0fbc4358529270a5432394c22b00de08bc321939315d22b8c1c68b27020e1ec43b581a7168e1d4c319872906b20dd4509853d27511ec60d38573025604ec3db8a1310ee361a394cb270ed6069c158817326b21fec4398c330b1a2d9429593c285ff01bc4db822f0eb223546c7810b0e521ec4321832d25c2480c46c806f05fd238613d8275070206a430e42ff8c8618cc17f47b1845e190c08588d50e5201bc5b58b7327261ec246cc759263613da3d8c76b00de26b4581875904561ec44c081a920012356394806f0c6626ec4de89b7135626844d287670ae60f4e1b283d28e5308bc320863f04563ff403787530eb2267c394832d25c20afc4d48375068e0d2413a81d511ca171436f8669074623a446c88d50a5210fc34693c911c126a6a7e88dd0b891ca64cf810b00de08aca3a8729136e26844de919302e626a41ba94bb12f126a63a983590276142c9b7472980de267c11786430c6626dc17fc9b30a023dd214bd2cb25da49da085c22f0c8618cc07f810f021a0bfc08584710ca20a5c193951916462c6458d8b1f0ece15cc0d383890de6112428086a927450a5e115822f0c86043c08682ff021618cc07f84710ca20a5c1af8669087e1ca40d389a916522c7c34689a69353069c3b7857319a61a344d383d3165d269e3b7850124be30aa3d9c10d03aa047c6514297821a0424162810f0c8618cc13d86510cd210fc14b8729a9d22ccc5b694c116450a5e087810d0c8618cc2b9876f19a61a3414b8b19163e0e2437986a9199230aa14bc1c5021e190c31982968ca318cc57f85730ede069c582947f15ee2bec43584490a02163a238cb6b16e62c0ca928c970ed62cdc5718b5d164e0e2437982b30d6221fc44187f910024eb4187410b85fe0434037863313762684085835f137a26dc4d589a50ece15cc1e9442f8af20f4e37987fc821701bc087810d28ea26ec4d0822f0c82190c08583d3030e063c217816901ee04744e890712136142c4e1442f80de0bfc4dd822f266626844de8979136e410c4d542ff821a043c0cb8187031e08bc321864104563ff403787530c66047c217837505fe1ca40e9826f06ba4d342e087b307de153423895190ece25dc1938b231636194458f497795fe2bdc57d86518a02379a238c633045601bc11786430ea610bc1ba82ff1ffa1904086811f0e5209bc0e98187032e063c1ae934d0b821ecc1f7854d056207540e2835f08e219a421f8651223a102c84d8e2d21323fbc38b90628a9b2dac9c9854c8e530434a8742ff84561d4c217837506be04340cb8187031e08bc7fe806f28ea1ca40e281d304de0d749a685c10f660fbc4cf89a12666190c3a982ff12ee269ca5d89a8933f01bc4dd4729821a047c11786412a1d10be13d81d3085d19460c7835d056219445918b290ede069c346858d26e60bda328c18f06ba0ac407f830b22fa1fec346887316da1dbc616454d96d6284c5b98b4715d24df46c34471845e19a421f810d01fe2c0c57f876f034e11c4285858e88e321bc3fc830b15dd10be0868109031e3ff413b8359046e0b242e0918c85ff063c1ae82b101fe0c2c8be87fb0d1a20cc4cf9311139108be23892570e960bfca798471036201bc8b7822b1ffa53fc1178651085e187413b827503624edc0b38223025110be037924b0ea618cc087810d204253bc3f9842f0a9a4d52217c5770ece39eca898b3b0ffa2cd2117c06f24960bfca7994ff0d1a11c40d8822b0aca08bc1c0827b04ee187408687f3064e2782117c2ff29e61594037924b29fe1a348b7822b048a0cdc39487f3064e10bc13a82231c6a429c7f98615045e46b44458c81214945f619380ff031e0d74158830b288e0bda217c2ff29e601bc92587f3064e11c41158ffd046e4084217826f13c3088c82c442f846e06c43a587610ebe09ec1a581a113c210bc2cd502180de45bc036918c8f67063c0cb808723191596a7f83712a050bfe23881b100de08ac319875913420bfc4d587b30aca26f41b286f32042492ca7a89a128ea1fcc15987fd030205f43f6d43306151ece03782ff08e206c492b89ab249653d44d0822b0c6626f41c086f304ee1874087810d29de51d49b387f285ff01bc8b7822b0e5254c417f47298eb20cb49eb42ff80de492c4d089bd0d1a08ac7fe916f0ca225e499e94f508e251d43f986ab13721b2c4d880e10a7e1ecc0e282ff0fde1fb445f88ab22fa1ca23d9c27b04ea08dc1a58ca303621d843af87b30342541c4f0c06701611ece087811d29e23c02365c74b109111c6037924b04561b2c4f087b3272208ac037924b0d9627843d994f329b2540c238812f06c64844a569420a5db075413a47b3a9b253cc3b785730c661d64a7f87b3035211c41b286f30ffa) (q (ReplayFast.packedGroup 6 0x1ebc666807281bf068c29594a50ace2d3a039c7530c661ffc41591f7084611c45b0404d8e961d4c196875925c23ff4086863f2926045417f82c1004a1cbc295926106be0b2c3218d8f2406236430b82b103c61dbc2738c2d10de21ac43687ef0dfa113c41587ff0faa1dbc0d3867100e618cc06f91f705fa0134280850716ae54a45a5404d834e026c3198d4b0ffe47dc03987530eb2379c1f7804d07a62832026c3990ffe47dc1c481a70ae6037495c812f01164d043c9833f0dee01340dc933485fb281c5a094a52a522cf206fc245140a2cbc4948ad3125a2cac06e8099050a4c449728227245a0efc1de82750fa218640e2878f0d22037c17e42ff8b620bfa273c76f240618fca498759022a190c7fe87530c66247457d897705fe140435483ef05820f4ca6d442f867a1d6411e822f0c860cb497082970456042c31f9493056204543a5806f0ea625345b5939305fe4984397835f166e53b429581a70b1221ac3ff91f70aaa2d9219ec06f136e267c1178643047a04343ac8d8f065a4b8414b920311b208ac085861700de18cc3b78999135626844bc89b3071a04bc1b185010d52484462e944113610bfe7fe85af03aa4c8c13a423d845e190c2a6823d199a153411e8b2315fe0a5c11786430216156411582ff1ffa251493b8b3305662d0c1938ae70c8218fc3ac833d16b2043c3248b4f0d2610bc5b08617141e068c273461783520dec32844e786c647dc9a4938e885f52d42458a0f291a0d8c070882f0fde325219ec23d16462bfc14b822f0c86156459982b315be2d0c193863326b21fec41983b725c908f62a6844f04563ff411782970a9a156417f87290ede069c32186410c7e18cc3ac823d064e249c5678b1b163249dc19e8b1f021e192458e85070b1e21ac415885325ca0ed427b846b09162c84296949c867b08bc567864316361dbc0d38633085d08f61158ffd045e0a5c2a6855905fe042c39486410c7e1d6411e86490a16190c319920b06be0dec19e838d0132139c58c8b1d2502280a273c76f034e163c43788ad0d561b6c34994b7126624d430b8b3c867b243c4898ad715a62b3c4fb809b0712185a11ec50b0ede069c32186330b1e21bc435884b10561ec41c68099067a08f458f433d8ede069c2c7886f10d615cc32187530c6649841bd84e7020e0cf43c944e7927624e459f861714150cf63fc86330d560c2c43e833d125e139c59747b1922a2b6c56784e789ce49da394c76f034e15cc32186410c7e18cc3ac891d15e62bbc57b8ac910ee49dc1c486ab0892043c3248af90a0e163c435882b10fa4b9437c83b51c362bf2328c61d04ed0bfe3d982fe8ab3153414b810b045e190c3a5806f04562dac9c98b4715d215cc0d38b37164e0e242ac865116ba041c3db884f23e919465938ae3166e2c0c1178643168e2534320863f04563ff43a98759021e0bfc93b864916a619443d78729294a284c1bd92608e531d4c3a5852b0a761cd41bd8a128ca31d4c31987590ffe20ac97283b509ee122c5b2926106be4dd22acc12f026a284c5b2837b23fd153603789b7133e01bca3a8297021608bc321822b134226bc22089a513560acc4cc854d05fe15622a6c0ff021e0c2c4d985010fad0bfe32081d504ea543c093861c852f042c3a9822b06ee4984117410b84561d64085829711c2538c17f447187de0f4a217c50105f10f4e0a2852885ff0a5c11786430c660bfc5b594e916da2bfc5918b3316860d9421742ff8456042c14b88e103aa0bfc11786410c7e3ff43198759034e11c426d854d0ca21ca4346864907a60c9c3d846498dc219221e9c68d07a61ec658c8b1d06ca1bcca9543d38ede15cca1a83d316591ca63b781a70eb22ca4227951912aa1aac93b95170a0e5112328c76f0ae618cc3ac891d160a51fc93b886b0dc230b429c8af88a9b069c11588e103aa08bc3218ffd00de1d644a6939316e62c0ca9292770ed61b8459b8b530de614e434a93650e4911c617f81a70ae60a5c11786430c6611c43b787290ca2153422786a90a021a343b78573134e163c193886b27ba2c622a6cb2f07a62c7a238c47116ba041c593429785fe042c117864304561d6419b854d065a363c9708115052e0e944a688d9128a1d4c31985730ede24f4498929d12aa245435486f118660e349264297857e3ff414b454d85fe042c117864304563ff42a687b1128a2db4591838b0d56235456f8ccd0c862d0c2bc94e90c661d648c984f5076a4b9441887450de22d84334848b1fb649da46ac7b105fe08bc3218ccd0f622b7c117864316862d6457f854d16460c9c5b6868d29d218cc8b547b18a9a0bfc085822f0456235422781a70ede190c3198759129e254c4728327159e2c6c04c89810f62280a472c64312a6069c3b786330eb2239404d89812976280ca1a8a09271213d450683b50a5e53ea472c64316361aac4724953834e1dbc319875915ee026c4c087b113f5253e0d3876f0c8618cc5949519160a253c4a98ae516920e2c04c8981142a142c30b49818ea618cc3ac81a906ea490409d83590a5605cc9d28d4a91ab153417f822f0e5221dc22781a711aa2c7c474c6ab064e2396285876f2879235634681a70ede190c3198501134e163c193886f10d6212c415823c90ef190c31994f88e53190c3198cd28a9b0bfc085822f0c8601bc11586330eb2) (ReplayFast.packedGroup 6 0x2f8610c8be0907301e41fb44558af215cc3e1883922e2115410380b300e1150e0a98542a2070fdc42ed1af10b943be066802ea087373c1f38de4a04302d422a47ed8ada1fb224ac51d0932125435d936ca003184c1fd4ffb809246927f9c7710b193f6e95d85ab25a52f66020805517b13eee1c886b90ec53dae0308f6a9f0f06c42ca4f758d6e1b92742d1630409394e74282f505be3a6a726ce4d1ca60f647314f6b8bf60f3a65bccb307be32da7aac6bf09e93bce1d28485251d3a1673c82e11e5d386e32286311c360a3a73dc67b058d397e2ec93e29cbb1a2ca414e578cfa19e43b1489d84ba012c10b889c9c37029c1204a3b94760aaa336c4610cd9382e380835c9c031bc429987209a031dac29c86950de64da42c34cff9a0233fc0d04dff8d6a1acc2e24deda11a426c25690629bcf1b0c53a4ddb866246ea6b9c6b70dc535569fc91bd2395335e35c8f54999b1dc46664cd38ee61cba666c1a708a6163a664cded05c2380264ec62d262e000a623c6b709e91246248852897bf311c52f4ba9a496142454bd421136108fe2fb876281bf50fc9358563047e073c06f8b99152e04ec1bf817101ea0494793806728764c825a1c15d04f529ce5398ba8847f08fc2b181ad26f2037c5a08a9702722d0c5ef94f7082d2f7e02191950b5a4b525a1c56301be2a5c09b8139031e06b49bc8b411866476c07b8749025213641d78b4304ea019c12183350b7a0b2c9f44b43873e3ff4990423f835a158c11f80f709b22e340948b3f8446489a11fc23f01be158c0208bdf152e04f409c8b3f16864aea59fc56301be2a5c02081bd17322d04935806722de4c8254bc1ad0af605ac8e8874f0b2d1d9619387f2847f06b42b184570b29037e0d68563032245e40b580df243e115c05480ad259e105411f83a325ee06f413a8d7281bf06443b28cc901be00741e647658ac64b0c0d6816b16822cfa06fc56303224b0c0d6816b01ea332403e8c9d012e2d04619926b27a6165ca1f87650e8e4d5406f8bdf04ea092c54b40dfa58653bc9258c970a06037ca904cc9993a2d04651c051016132762b181ad08c6165264bd4f31341311e51f82a1130908fe0d68563032205ac07a92c322f22d0464b8375047e16b43108c46992f090ca0885ad188f465420b4c338ef6165a616c0f501de0e4c94781a102724bda526ca4d16052d061c981ad0af62d0408d8c2d0272029c0d04c2d835a158c5a085970e9603d407781cf17cf4f64017928f00aa0a4a5a0c563035a2d042cb4ba9960629c434a8a80949b18243018a4c96af082410a8fb2968306b42b1816b03222e6409c813d02762e343a58293236601542ca812908ae08840388043168248fc20b4b47837e0a525a1c5ad27192d0611a938c967f06b42b1859508c6115c2cb874f0e8e1d248d4936d246245ec02d85b701624d5492d41cf87460e7c20b40e38072038c0e74b3d953251cc5a84b3b954651c45b740218b76008259bc6a90a064bf254bca9b15422a5c54e8aa5154615dc35483b70a0618dc6cc86f11aaa4bca597ca8716572c0415389a0964f16dc8bd4b1f80e2014402b843a963718dca4b4b1980ae01c2537ca710c0629ba3f6c37b0e6d05d60bb81750fd92ba637f89b495cf159c39b4a75823235348e3899f1ed528363a987470ccd282e086832081db06c4073c77b0b350016076800501cd2826309825f1901281e5df8bcd0a6e28b231fc63f14b927d682f83e5210d27be0198cd68e53176c39449e18ede53a24e8c6bb295127263b694d0938706c472b49ad8c7a4b92247c6bb091d26a62ea8be68dc31aec37049a78d8639724cfc5fb28a111d62e88c9c873b0e7423a441f8af2107a0c1c575030510169b08404822317d40884981930208641098f1a93033e3c1058fde92ef1dbc2c54953841e086c7ef494f8426086478e493b9f6242741068f4a84a3094412bd34f04da095c1348dfe92733f047af820d21d124d6a5c91c6926724cc87783df21ed24ce1f283d7223524b686e83e3215924a608f81a0921f0f5c1f283e12235239646590fd0976128477c48e1a1ba3eec1068f588397072c64686a08db7015436d4525831e149246cc54110c2204228fc0830a3e052246ad0eb1f8608347b0487782a627ba427c5f503fd1fee3048607175101ee03d940c8faf129425b914a8fab12f425a84a31de51ece7c38e8509623e623d8c29f12211ebe1948a908f1f173c8b047298ba617347cd46f78b9e17542ed91108db717d4100469f8d3e131425790928d3f41a425890608ca319d434f463f96d20a7c56f461981a20522186c30d0a06142c53a46178baa17247c745598ab2442c88a84a3220515662ac84a10972453a2acd15b095a451a2a6c26b2589139e340950a88e3382c12f8e5f04ba382a217d0b921960f7486e43d3a14609ac7a643bf9c8609ac7ae42519c8a3fec1288f5e877b034424a433f9de612b476a433d826214c462342cda89e113416642ff8d560c2217ec251282d0b061198274852f08c409d837506b508f6118837704e508be37881310a6e14520dcc0cd0d05042e6c3920d25f5037e346869316a901ce1ad89f506ad013611792df045e190c31f822b1ffa1d2c3a98759021608f4196810d25c2045415882972926185c901833d085e0bfc16092610e5e0d7c0268aff15ce2ccc5a18a0f01be)))) (q (q (ReplayFast.packedGroup 6 0x6c47c38597087e1df403789b9016e0a0c44e443994ba0cd40d8812882eb0c9c159817482f71fd43ff817a8863267c0578f6a880715549aa4145828a100a202c43f09d50fd62ad83c7836616521e2c1470e120d621d8c64b078610ea00cc43f078a0f1c89483c5078e152400c843f078a0f1c2188749091610e43be8747208615e42ca81850366149c1fa8b7b08a226fa00cc43f078a0f1c2188749091610e41d891950a92004c00c8595030e13d420283ce8917151c9c481870b2910c61e383c50af215dc218848b0ef616645c1448b887e0f1c89483c488630f1c1e290430af215dc21f843109161a2c42f85930b36152c0c4895d1709217e821848b0d160f1c1e285790aee1ddc620448b887e0f1c1e285790aee10e45ba85470b2616543be81b3170211444e04439878e16641e24431878e0f1421f874b2251100e0a0802e87eb0fd425c84b5094634dc28c8d2e87eb34cc25684bf1b5214646de43c7878a0ec42bc85770ae60f1c5bf895712b210c41fa848b0766153c24086bf0e0e10e42e284030a41122e2b98579078e10c42bb936d16fd10e62458438886315cc2bc83c712ae15dc5bf8405086110e635d8116880b0f141d886bf22160ecc021854f2712063c2024431878e47ca1fac3f51a660f546ab43f587b60f8468f43c7878e0fd41e2848107620ecc88543c7a2160f141fe83f5076210fc1e38d5b09960eca1e3c3c507fa15dc2b9896107ea0ec421f83c707a2004c02d919512c646c21e3c3a50c960f1c8d880a90766010c97a43f5878a0ff421f83c51aa615dc2b9843107ea0ec4821885f0a9e2e5a218c3c5087e272c21c87590ea610c49e684f2887310fc1e28439032e257221cc43f13960f142798751087225761fe91b0887306442198528878b15e42ba85770ae610fc1e28439175a2e1c4ae89db12d213cc052874913ae11443358bbe92bb10e41e2895c92d315cc21c8575087e0f142bb8bad0af22e1c4e583c312d225ac1d891b113b613cc35d8d6093b715d42b98577021e2eb24e5c4f109de065c3ac843a92bb15d42b98577175a1d6491844398aea15dc21f843912ba03b45d7495d8aee15d47b98439176210fc821868b09d62e5221cc3c507ea0ec4821885f087120de0d893ce887310e421f83c509e6061c2cd874b01ce16540cb8f732086156c41b91b1081e442a21cc43f0af215d43a487590b26166c0c484392362156c5bb4439878a10fc3a4859b030e13c41d085930d7e1adc35d8f730762410c2ad8575106e25746b043c5878a10fc21c84eb8ab63e1a21cc3c507ea410c21f84eb298a4acc0d9874b0ef6165441b8439081e370c1f08d3c89d70f148218575087e13ac2c9877b0efa1ddc4e544eb878a10fc9c083c50ac2276c1fa83b1208615d421f874b0ef61df441b84eb236211445c48b9e93b7410c2ba843f03121654073859b0efa1ddc2ad8837014a272e2758451173e2f143458bc6906f15e42ba883716ed13ae4e589db0d1627721e2c3b10af215d42bb8573087e2eb45c38db1078a13ac0548433082615cc2ba89690aee2eb41d2804328aa4652275c5790aea15cc5c3843f09d646c42bb8bad1b620f0c4b483a507ea0ec482183ff0b8a120c5ce8b899712370c20784b91a7913ae2ba85730aee2eb46d884eb12d215e45c383a507ea0ec43a5899309062e742ba85730dc6370c2848bc09b6315cc2ba8579170e15dc5d683a5087e36c4a37843a9b6315cc2ba89690af22e1c2bb8bad076210fc0cb8f5509ea1d6435d84351ac30ffc2e2485f893a36c425684b110bd356e21a84370ea64cfa6a9c5210a461d4c9a54d1da7ee47e2672c14725c5326e2aa852092c715dc2b989610af22dfc2ba8bad12c61d4c4c98487295d31062cc8b84906f15e42ba88368e0f1c0c38385c49717029421d4b899ba612fc261885f9a7a4fd4620483797121a2c5c547a9848a3fea1fad0430f520f8c41b8c9b07ea217c2a083e71b510fd641b87a90762410c1f38da90766103c24e8d7708ee46841fa485f87ce36f241bc3e7180a410c3d483e31a6619641d885790ae60ecc24e84cb1b7a446c42f8837204132c602384cf232931e625f8dbc90bb0bb465843b1a086442c1d88ddf0f530f9c6e4447f907211ce23988288763177c2d585750ae610fc1d88c791b860f6c6b0804323e60eb423f840f07fa374c38c84b517422e743bb859288ff10fc6bf861307ea20a441291af0f8e20fc44591471a3a11fc6d88415181e1ea48a5447f8aea15dc339854108ee11fc6e984b1017e354c62043b187ce0ec42ef8c6d1aee0fd48d7888b2316301222ac3f510ba446a1d8c3e707ba356c2d585df18da16bc2e383ad0762103c6ab91f307fa115433a8da909ce339222ac65900ae36f46028da904d600d492d84551872225c17a88209ab719641ee85df0b6616c42e385ab0aea15dc33983b10a82103c6048c711ab609ac01a805723e61154200883f005e02fc23f514f886645ea8a5cdd922951ea601a8dd90f5231040b38d1ca2974a6c620514784d246aa88ed19d0d2a47e241cc5790aea20e288dc5750ae6446a23bc5750aee19cc23b510ba2160f8c1f08dc2a21734f464dc3e71a6515062ba85770ce612a42a08c9b08ed15062ba85730e3212a42a048af8aea15dc2568673221622ba88dc7190a81442e950847687eb15e42ba861307e9) (ReplayFast.packedGroup 6 0xa744dc49cba3d63eba4e0c21f03b926fe4b48f0f04223d324b5d4c709b125a610b8b5692c73d343668f5092bb191402649598e92506a203c4072361250e03d919f1135248e10d82151f1d217e90184ec9007028c14947fd821e1fd635b84f2870f04c41c3441f871a107c4d647eb86522bba3f3c1a728f91f3e3ba929888cf180c2334595872606c48d4808325b2037c2ca4735821a3e02399c1db0ccd1c86361927e8a97152c7b6471d8c061c8238bc36505664dd49d893588abb15743bb85968e2b084432d826503d21f3c3ef8cb88c530684093831c8bdf09f466c45ed884e3daa256d221000911d616f82f105ea3a62237c46f05ba0bbc814446f9d960b5c75343c18d72376a0adc12f06d6056a1c3c1a50a623fcc993851483d7005402092d483cf298c15489bc80ef300c6e3807718d609ac01a81eb04760e3c1c9820913521ef43e291ad0f3a07a465f9411194235d203bc0770302079c68a8c031b8e3fec1378cbf047609fc66c91ad111609142378c811b8107ae6e38c0303d631ac2ea8387071e079c68a814b070211bc6dd870d033206740c581930722054c9638c3726e2338c168812519fd07ae1c781e71a2a052c1be826f180632fc0f585c91b810e1e0f38d15071e052c1be824507021c3411d8dc71b9a1744601838708de18a44458895235a1f1c1e08c6b04de07a465f43c1878247e2237c38f072618543098cbf282235d21c3cdc7070e197c6c843c1871e0e443f5438780ee10440c042b793f6549c50241e79b9a079c61b82f303ce30dc1af818b03264fb460141e780ee060402381e718d611bc1c7839126e2338c6e682db06be1d5c3a78dbb0e661c7458241ed8eae1d3c39a41e79b9a17641c7839126e2338c33a82d706be1d5c3a783931b8e1cc4601871b15ea00d42cd81ed12462bc456682b70f7a1f1c0f38cbe80ef01dc6e342b9897e375203bc0771b9907b66e282d7235a1ef48fc41eb84b208ec1c783810e1a336c44591ad03d309fc66c40c5871e0e0203bc5d3072e08ec0db8bd5071e0e1c1c98077093a12b426284bf1b4e30dc6dd8c87019a338c33a80c503d631ac01e81e9197e50446ba8c030c2601e423e91f904d64b1c3de87c50e1e1c548d788790f3a472c2f885ef0bda023c04d8bd283d307ac635803d00ee12742628c37097e36ec2568da7019a321c67180c50cea174c1cb823b036e185412981d10f7a46b43f3887903d20ae4006827f045907a611d81e919b2300a0f5cc0300ee131461b84bf1b7612b46d380cd093a359c68a871b190e338c2e9826d03d635d4a098cbf19b646646e241eb80ee131461b84bf1b7612b46d380cd093a359c68a826d190e338c0628675072e184c23a40c585be0b6c0628c6a80ef174c1cb838f07220e4c03b8cbf282235d43098c03006e360403c880d102e1eb43e381eb186e376463581ed05c20bcc6718d15058e09bc2de948083db184c11d81ed19c6321ca1441ed8fce06dc33a80c110f21e040f682b883d708ec0db8ccb19c619d443c85eb1b8101de1e081eb00ee369a1e0cc370e2e36041e087fd19c51c5e61b83a717ae2ffc67143c185c2030419cc03b078107ae3fa8c6b180603346438ce30e2e48a46dd8339099a03166b38d1480ef1ff46718675018a01dc6c08c0280ef18542e98397047606dc40691ad10f2300c03b8cd903d600dc3c047fd8c2a174c1d38397047606dc6658c8717ae30dc6d3803700ee36040618673101a1e048d6887903d633623fac38f0722094c60987eb85ea0b7c61b937119c51eae2bf93128f4f028c34cc1ab0d311e868b48b028cdb1df433647858ce6030c3d5461982821224291459b8bb250622cac195032606440c781850b3616543a485490c3213ca391c03f21dd1c862858771089a5252344c6890c4a1c82264c58b0992210c436464d814649448d981a10c9a3e02014c3650051146e35c86ea8927146c249447d8baa11f233bd117149d195673686cf1ce1093e708824f1c3917360b3827a8a970714729902f05ba3b6a26fc5d30b9a175c8b0448ba0c642342578eb288fb00d41358d1c868307045a3432f9a9a267c4d343098ef20cbc37541b5a64205a20cfc78503dd06060c08bd719aa067c6c18d41071e1d843a78391072634ec333865b15aa2b441598aca8303067c6558d411b0633648d6888b0c2a06041228340833f06041228d41071e0e4ca088d230736184c5f781b517de0c241c9838f2822348c6a08613030209140cf830a861308ec1088d3a836b315c1378d0b061206d466a4439806605440494341990234ea185c5d517ee26a2184c38f0722320c6658d2d1a8e27bc61341b59a8e0b6c33a8474830335040c0819f8cb634ea0c0cd4117de09943b0874f0cce2a820bfc03f1a9e057c8e8417d8c7a522a0bdc19f0af606342c080bd138905d63b584de826719cc23e4029864e0acc35586f30ece1a340bd87eb115222e464a82f7281e1b643928723007212dc2e481751006362c1a1834102fa04cc30a82530ffa195407280290f4d05d634686f30ece0acc193817b11721c8c392852b0d5622a436c85c90fd63254a0784b705ee036c0ba87a106021b1c3fc830906164d6410685eb02fe03fc0c081010ffa18cc32a860f0a1610e424581b500722d3c5b4894316b2199c3a49231271211ac5b086770a6e21e43d280e48917)) (q (ReplayFast.packedGroup 6 0x519c1d0803101464a1c5f391888063187c0bc86ed00620444394835319c632e41c9946700ae01c402082a30312049c0d486312312029c27687630eea28e443b838323ad21de1a391d68ddb17dc4e491f30c5346249ae42a38062338c51c81111a1600c4a33817902221ca4671805700e20a8c01f83cf1ed616d465f8e1b012e0644376862914ba261453181a728f6113c1328261011a37ac4f48a5b0aae05aa385d1831485187e01881790222338c02b861f197e4a1c04b81890c5228e412e82a30e162972151c2a313191c2ea3d89848c531df48ee461f9a2204421a8c1a9171d029e8c489c90e520d4c30f8350806304446888ce302f232e4088865300ae4d7465f9287079e06440c48197014e01c433485b50b6e17dc00b8031007e010c02087f5149e2d1c39e84f319aa18a41f2826512d23a1c5ab8d5f140a1024206938910ee3e52314c05702f232fc0c8818926ba0f3c2db8111250e01c400b803f2532065c2fb8cb9008225a42798cd50fea2d1c1328043149e1cf43ba8ce30412085c74884bb18262b3417a83851f850d46394835319720e4ca33835086a7486421891b286a310c48c481190e1609041a883530c511fc60d487f094db347453e850914d93476285850514e1338e0888d1119c534568458f8305c6434a688cf6b1a1711643344ce382f232e402b935d197e0f3c0cb85f709e604440bc935d250e015c1e78cbf0312486411892990eea01c4020803f002e16dc0c8827b07023356693816a99734cdc9ae94428e571de494c470ba8ce0e8400a8be71631165632f810a822305e465c839328ce015c088935d197e510c1e78d11032206240cb80a30b6e17dc14792af002e00fc2ca823105961c84620872b0dc61c2a395c70b0ef611a44e28cbc8e170cd4094459580ae05e465f80a31e4d04460bc8cb900ae10c4088918919aa01c400a80170086338c2ca92d91e4d16567b583fd025a188421389c9266e0e4ca3393570b2a1c2c395827a8e170464685928b09e61dfc38587629a17480c65487fd0efd338e0bc8cb919aa015c038933723122724088843128ce338a67fcf6d20d20ba476d4ce380860e4c79392d919fe105c13d816119c615541c04cff823218a490184f299c7005c00a816102911656213859499ab4cdc8c481791ed604b4088843128ce0e845f34cc19d923d7c17a90ec85b30b64178846e85b30b6474582db1ce50b6616c82f31e792f9e08c8be7238d32fe9ae8d11052532e60208b19014606bc95d85ab291e47ca458c8b107d531ae43993b297cf0e4c0d78069034203440408be693b73d741088f1083d708c41c0827a82f305e44ed81eb116d18362858b0e83d71ca433f899f02f2015c038804113b64be413d86531972091402080430fea2d1c37b827503d6504430685b5140a18ac8f9807918d6222a65cc17925f2267c4ed805700e201044b4811f066a2724190834704e91c2e72b870a93b705e44ed8bdf0ef21ca433349db94c205e44ed8a5d130a1dbc0bc8bdf076a113c28593b310d620ac334845914aa26b451f4caba822105a4edc17913b62f7a642c52f14b531d61ba92969733272418f49db8e5219b24e4c5f70d86329240ccf9d04123f92233d1d102d505e60bc845b08cd18fe0a194e4891b1dc4301850b24d9119e0d792bf02f301a402b83a10042510c1e785ab0b6a17dc0bc80b9013e12349e041b3a1ea44ec2628ee682f34ba40d983b508ce2e6431f82cd13b627243e6850b0c1205e41f58819105631d457089ad168931d614f8c8515ad276e5b7829f15c5119e97481b3076a119a4dfc1a50a623cd2233ca5f147e298452a8467088626b4417881b07d6142c655448da462123424292d68f9b142c304926c8367276c0d980b90176519c02b83a118ea06f402083ed19721d3c3b986e9023e26fc0d0827726421f341c04cb9990e1b8a655cb990c7d31d663a86e8992b116ca214c75990e06cc05c80bb18ea01a408f89bf0e9e1b8a4dfc1c128ce26fc0d04c878bee1adc6524c7593b609d41f649bfa8ce015c1d0888f0102329401780d10ff925a64b4946d137d31ae8d78bef88360fe24edc46503651fd63fa820913b51fd670b82171bf91ca63218d38836706bc0d9454b9ca6152a0d9c057074252ac05e80a5013e0084a2183cf0b5616d40d9804307661ca401741b3a9561fd405e809f014a104c5f7841881cf06cc07349358d8624d2620cc411601315e7808e8305be3a82620c9a10552290a61bc2eb05c64382151c2a314c1309e28c856e98071dac29e918697df1464204472ba53e1cac396876297af1c8406b91c68e531adca6544078152101a37bc6f70e52481a5eacbd50cc2509a5ead0f70cbe44425e9cf8f0d9e3e4a5e3cc7522ad2f161ff91b0975f2ebc5304bb1835230b40944baf96de0aa44dd4b9fa65e2e7c75e84b91d952e7e25d84bd21652e561548a5696730dc459c4b89a2ce52125c1c50709f229e25c0c43308252dee83084a320d12dd676d84b51da909361378b90845b093413f86151982002c1164b57897604947434b47968e084410b8f20968f3e6c1048fe295eb47a43164af18ace136256acad9053e2d42568cad9053a26c2566c2ef024a3a42565c2d91e71293e5278f1304223da2527c21704123f2a502ca05042e08247e84a059eee084478b49db8422383a45bc8b715c2) (q (ReplayFast.packedGroup 6 0xea40e285dc805b008c0168954804708f40c18111128a008c477852b0a5e0aaa11ec39f074616220bbc43f08a611244a481771261060e08889450ed6101446e81a70b1a21ac11e8937083e04444a288dd034e006c48a876b0ae611d41c6839f07460e941c4841310fa116435183e91262060c4a682f91a8d107e202801b22dd101608889450ed615cc23a801b122a0e341cf83a3074a539c4a48639013a104c22d89311aae161c70c886b110220ac1f48d991aa508f601188ef0ad2073a0c1c4f9121105de1d083a30e71044601180df11dd008e1cf83a308ba251401181a311ba118c2094023804608f44a6876708ea0e2400d8915071a0fa422e894502ee220c4008d8b0562227c097809d07460e943db80ff09ca24f40838927022224fc2a485210ea24b84190832d2519044600d8915071a08f44a683e90ece11d41c4845d128a05dc44f8023025e02743db811109ca24f4440881f066e052c38683a10a6e14540c18d4509c6156c88f411188ba2514272893d00460dac11e894d07420e8c2cc8457127e10d429b81110e96212449b41778aea15e449f85991261008e011898d1279008e2028177004608f44a687670712006c48a838d08ea0fa41d283a3125e339449f857510fe212c59b4405804611d41d283a3125e339449f8537026208f44a6876707d2006c48a838d071215d4440881f0a2a4b24419889f08ba251404e87b709ca24f4648841f080a24da272c0ff0c75008e1d1801b122a11744a283a11262008c22b894929aa0a8446e447587460e943798be688bb0e2411e894d0ece0fa400d8915071a0e8c1d28573034a14f46ab858b10d621cc44093dd17cd0e2600d891507420e8c31986390c7a252430f8930847b027411e89450ed614f41c4893f0de2355c0988c9f127a06942b9801b122a0e342c5938710d6041c42989270a2a1ae46ed84e5251a21f418486391291027600d891507420e8c04c809d11ba24c422d94d487130e2411e894507420e8c1d28ce50a9e14849b08753032210f4498892f06d614f40a5870d07420e8c48e83811c1242ec20e90c4871308f44a281a50ed60e8c1d2893707123394497812f06d61bcc6914389926e08f44a283a5127e351c29e81a50ed613e46b493270b1508f600d891507420e8c11e8949193e24f4696893708ba24fc1c48d6911ba215c231883129aa2a14498445d8a924d840c28c328713006c8b6423d88c203b2011c3a10746190c22e8434803724745ab8931004625142208389003623bc1d283a3047a339449f813112aa1bc401189450ed60dc40d28d1f126e14dc79a80db24c908f611e80239772008a11ec389003624bc4aa88ef073e0e8c4a285891c11006e01192b3003624dc016c567039d006e4a2838911de14ec00d8901034a008c1cf83a3039e515c2098555129210fc49f8ff3026221b437e891d06da486a00dc38911de25140d28023073e0e8c00d892f0826105c21f852b1a82159c43689370dfa529448e401b8146170401685b1003608c41bb823d051a49ec0ef81f305910e263da802308ea073c29580a31b5624bc609893f12aa1a644a4876916ae24c431b86f3071248ec21f8579073e0e945dc8569128a24dc28285871c3221ac440885307d222f46a946998f4e008a23ac02301461a6423a47b5873e0e8c376c56d082d11d623a806f004511d647c890088df11d4237463b87420e942784589887e104a2b7c36b180515666c38e090c75008e1cf83a30046105a0acc23104ed008e46e80230c8a1d646888549127e15844aa86f10ac623bc098855b126e2d04295894919c605646b4890882b30e7c1d2885b10a61ed445c81592466036c87e43e987420e9435586a9124e497449e439d9f761adc493893d09f2041c922858880470e7c1d18023082d0aae376893e8047008c693867f0ada25543e4894511ba069c5ab89310892155c49f93b910da228c378876b0ad224dc4a6868b2a5a38041af8263120209dc118891d06ca24ba011cd270f92251446e81a716ae24c422488ef1a76022c0448d3d048a194c13e8023040e19fc15587dd0fc6205494c91af129a25146ab88ef1a8221ac429886f10360e7c1d183a50e921dd44aa8d5b0bfe18041ce89370ade1a2c2878559200244b21cec52b11a612742a783ab127e0fa409886f110ea0fc428a83bb0739356e4a28d5725622426484893c8047008c00d80709aaf0e9428584ff1aa725346a3c7fd127935062958d870b1225542828567126d34ee46e8d270f9225145ab89310892026c69d4d3d91de2d5c49888dd1a4e1f244a28449013624040468d3b8cfe51e44a647c98efa1f22696c1b12769349e46e8d11168225241cf83a3082e15242b185610ab624fc4778955126e04c43788ce30ed2348e48e8d1f81c21a54a434d119a2234761cf83a3082534465ab846899c70dc448e4cd5836230ca64fc6b712111c9e1b587269683068c5a088ee99370e8c1d286ff1935304e2ab86ec96af193c5ab4be7925e1bc4672893e96af0e841d180af08792b3609286e8931b0e841d28877821e13c239cc64308691bb609e93608c3f116421a4353815e1ce2151c2f11e6d05e609781a50ede140464f886f10d621b445687ff0dfa47dc0ac82d305c24e62088c6f11ad21d9c3458853201d029e198932c806305e4088872b02f2044439483531972) (ReplayFast.packedGroup 6 0x2a622c2c57b0a5e2d3a236c52b031a06540b742598af615fc2be8ab3156e11b455542538af615fc2be8bb7178611b45d3400f84a61614a31800f18fa096462745858b0a09ac4904253982e2f7460082530a221e22490cc630a2231a248fc01d00e124766dc82f518d1246e48d8c49183e0b7c612491b984633d416e8c7e89a713646d984d2922b172c2e78c7e9223141c93749098ac64efa33eccaf0cf9241e41888d2920b3cec17a8ea4920737e417a8e1092030204093892891ff267c6a640ad815202b442b44ef89de044c27848fb82e6339247cc9ff0a6e2c5247ac77d109123be8e5919b101d23b617a8e968e3b0c9c38e48d783524b0c07b83088533120427842479ffa0a6412388d68533025c14c88fe91d70f5c72a48e785d62c0a02fc05f19f523960d5856911c7233c0b548e19ec20b8479648df815a00ba46ec1a72a5913be2778d4d0d760b221a6c34d07012106420889282fb2b2457b8aef02fa2bea46dc5470b2e061c9c445f384de3fea11fc5f3047d210e36e84c7108622aa008c0111761234e00893628e470044391470780221c1a0a2c011028906d600881b4919f004499048cb802237fa45bc0111859227e008899291330044626488380224c7a440c011277921fe00891c290eb00449e0487180224bda42bc011271503ee00880fa9063004491b47d780224cc23e4c01124b11eee00888ce8f6f00448dc46fb80221bea3dac011231d1ec6008918c8f4f00448c8406580220192017c011005d171600885c48f47180c9e847999992384a3c9c7190c591ce62d281cc84bf097412f8e508e130cec60c87988deb1bd428584ff12cd1bd64b8850312c11b9e34a85390e4908a611484128cfb08ec63b821318a50ee60d283b887471aac1d143bb86ee4c0a16cc35f05b100f627f83ba805b00f401644938cfa124a359c6ff204d166e01a859a8573175c15c46998b9e2f82248c21f1fb505060a084908c8f1acc63344078c8e101a00cc01918611a3e00c8d288c7700646cd46398032365a319c01919c1187e00c8cba8c03006463245dd80322ff22e1c0191b3d170600c8d6c8b6300646c6458d8032368a2c5c0191b251626008827d012e4a3a2a9c503113114d629b948885f313fc17c4361897a1f5a114c4190aae10220c1c1c1037a0d8404b81830a6a08a42a9455f814a46c21b0c183274223fc1b0891a8307070c0e0818324f624aa1a0c32d0631091e04b829911b5060e0e081830a6a06f40df8247030614d40de81c10682154ea618f24868309fc04b418392a214d412281c303820dcc1a0818311d914ee00c8d128a6b4e8447f413d827a154c961444791ea251c04b827d0f61091e7d08f1104a63f0204bc911037e07049288096822f043c62340979222045c04b82470a6a11a2123c44711ea24449ec8759048e249448893d9037e070490c853b128e070c3a9828d03220d74495943b12360c8c199871d129514ee04b89408a6b06fc0e09218888f24440df81c12432111a224ce0b06f9111e4888117292214d429d844711ce11244ad453b837a06fc78c45359222524404b896f0552238a223c0971222045c29a844711c514d604b8911022e114c2258956888f111c46f43699f6a428c1068f4e868323fc4a883691255045e057864f0681025e48893d9037e070414681890e96165c488949127b206fc9ae81c1051a025c0c48759048e14d431985c3005606f42dd81c10a92092c7fe8499022e235c47d89051206241c27d86e68a6b1d2c9a24405828e1012289c011035e4cac98f41ad835a157c0b544f98ede024227bd27914d513964e491ba89c708344054023a1fa232c4728022895f010c038447591d62484298891e88cb14d429f853b178511761b58b04884b13fc47044239c7a43340a98ec0883f06940d189b6880b070c0e0870906b90fce1e8843487e322dc5ef43e98022065c05480ad0e4604a21eacb51172a26c21ddc63d15250ee629d94a487531dbc2c343a58efa4e021d1c6090652310a1d0c567082d0e7e3bb89c2873b2574333417986c614c40bc42f98c7a0be21cacb7b097212848494389835205a4184c18f02510aae1f283d7217908f61f390f283af09ac7ac41cf8bb6075a0c1c13b06a905de88c83d507c6448209ad0b907b24372088c5db19d90406883911f07b2454207fc2f105de3c0205bd01905be426a04ec24503c1026635c8308805b176c8b840239e0212bc8a4401b8ea21cc2008c01b072a0e7c1d083a511a624541c6802312aa004401689450ae6355c68e843f016e23bc0d28101048a02741c4845b193602642328931127e25242988771200a352c17c91c51c3221ac1dc893d01fe20ac27b84230d461adc1f88881129a1bd428981050c0644042e987828203240400d89151a3a0044232829b129102de01187b512a902660118955193624fc008812b026204d4477892f0ada0de49e2402d8022008c95989548023006c8b7801b122a237404c802312aa0e344698395073e0e841d183a50ca61dd41c4802d126e073c295856d0aaa1584477893f128a068c098857502ee104c22c89311aae3504437886b10e221cc41587930f46109421180ff07720eec1db83f307e224f42bf925d09ee249c35187510eb20e74080894d0ede220462e86f5125e02dc046808b120200441bb88950f7609ec31686010d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c57f4a1f85da3d8204cc779246a026432e8204943b233c0d04a1b819600ba50bc051256928063d891e693ff16f416349fd864e2c8a4c6d3bb150d261e4c68986833b062c0ce80bc93931c1c29049c385d20bb47c941c985d208540e4497fa44225fa4dfd24b0a0653ba4cac2e905da3e0a4c9c29d15911e360db878c932309d41a5827a931b48242228aa6930f26444ca4983a11e054c715497d806601e430993fe92f7176401c944890774fdc4d4459d84ba25f42ce897a8f171e2c3c94479a35e20ec800800d08f125f605a8035193225c24bdc0b500f250ac4b849738f4e13c24b8c03527f113f613584fc92df09ac309830a928b2514581496d8c26474a4b3c4eb13892586041807f0d31257e7a482091f5d256e0a88033285e000a4abc2f51d81240e4818e7092ab0bd4870467b8cf60b22221c443142d25464a8844312bd2546585844d16112536383852692970a7456d478d8c260e6c2e886730f1a203a27ec07909f921ee1298b0490471a6426a45a9a4064b04a2541338ba2184c1cd85110ce621ec2d48823107e04ca4a4c269128f099c73249458a16140c589494183761352062c5810e5e031249fc0f711c924f662b82f505ba410249bce031e96054c73a40d9817a35e406c8874926706bca5581289263050c09f802e925f13fc57d492b930e11142278a64925324cc88c49278352018c44081a1013e21c40b54925872204340d043579ade0d5a490c0a9013e11a228dc77b0a3519e60d58678922b1dbc0d387cc92030e4c0d491a900da233a470c1af01460682237c46f11c239da47ccb8b163d1106220844d088626245c58a64888329ec4c584411716299a468c347240522de3bb85610b2d217629f857e8faf06c4253c10f0251017602e805903410cfe19f84a71df212fc76844a7894e12a476d433f867e3c1a3c4c08102911b0e04081a080bf1b0c08c8a7517ae00bc43a81430341001e003805e847f001c11f4763800e24023afc0071cf5119e003846686a3001c1a84011800e0042326c0070c9905fe003817e877b001c1de475b800e32a23aac007116d1d360038e848ddf001c95746e5800e3eea34ec0071a9d1a6600391d08cf7001c33d4679800e2e3a068c00701a119be00387d68cd7001c91c4665800e476232ec007249d179e00388d08b73001c33740c7800e031a2c0c0070ec5068600381a08207040c538457f8ece1bba2bec1a9171a04a22bdc29d136506ee0038e570cb90656003805f079d05ee2db86790642537c96940078b0215fca21817b000e0e9c3328d5882f706ec1f28007832a001c3af874d0cd606542bd800702f515ee0ca80071b2a06ec0ca800728ce0f7c6a844fda3f200d46254195832a34d2269c4ff173512b609889be88db141c27e8b1283372c3c2808b0c800f001c2088d5c832b06ec1f285e6831b09dc7fd4103970629f2007cafd15fe14bc582400782060654003896d001e34245f5846d237e1f0c6ec8d04801f001c4b6800f0376040c2e7849d04320ba434c880b27ce1f143e180c32442225c0028153183a1b3c35087190af5001e3ad81950e9a1b9408181bb191e2c0c06d8007031a0bac60e418d832a2faa081c4ad020606340ca819b025111b60ca800f093a15fc2be81530066039426980c308da3342256c1bb032a003c24e8c5518fe1a745ee800702a6217417684ad1149134e0ca800f093a030407482d305c2342224fd1af10762eaa129c8f90a7a14bc4fe4195832a127c0f185b90375065609281bb032a003c29583df12da13546e8946505ea06540e281bb122a25b4007849d19ce301c12980c102a618245f94195893e134c49089d50f12049460f8c7f0a561d543a6818d032a1cbc63e816b17d21c64500478989a6127c007852b1242275409284d508d61e22490c00f0a56316c08184d889a7003c24f81e3074e14ac26c84d30b5e502c4b983d718dd24767ec91b70ca1179e2f3857f0b02510c690491b806a397a3c4c57d0afe246ca25891d1869094e007852b09aa519461d8c0702a6094a099d001001a04ca328c5d905be19423c1c6150f051a7633986750f1231a22bdc57f0afa33bca258db6893f127c58b869d0af51e26a328c508d3b51640dd89150a5606340ca82110f12001c0a980db02d6248412e869c924314ac3aa874d0e5e31f432d871914651e2629587550e9a15fc2c0872f182e196c38c946717762e4c1db8bf48d3b06ec007849d000e00d40a9804b05ea1f145f9879d1fed15ee0dd89150af6160463f821728b23074003815304ba518405980b508d236922c2c98312f614bc4be449f844614ac081800f244e136219cc339239d003e007852b28b5003e0078585093e287a2c2c57b0afa11942c2852d0a6628c22c2c57d0af6119451585391449127e007857b0afa127c50d8a1c893f15ec2be853d0a6e2e72007c52b032a0634007816a88db512c67e42598a062e5a129cdd118de339c26185d90072030433a869c801f094c081944d01b614ac3aa874d0afa001c12c800f0e5e30746088c1684b3513406d849f01b6001c603425384a614ac0c6819502d5094e3c4846d01b65134129837b04b22482129d44d01b6161449285330f12094c49049258f1215ec2be8b60893f127c490c00718011e262c2846d0afa14e42968b6706f62a722c2c57d169a16145aa846d06f6) (ReplayFast.packedGroup 6 0x4fe498b880e84b309645d24ac1830621d22f1c0250286178a528ca6114a2294c53180291485123e162848f058d2abe6628ec31eb20b748114a93996e195222ec45d15e50b0ea938b3880cb060c11b835905860192524c7a709e508e6934823921fe0cfa269c5050a16134a05dc0bb017206822e2c5c50b01291643a91a89217242c55242018e6a06bc02e88e1040126061958aa292bf26044af4679870a19e41bf49118ede1a4ca348910812302445484a3d947a14142848ac0945728ac79f8f1104263d72515ca2b0432082c7df405f8722017a520c0d1093104fe09f8882889311241c247af924a020c441465d8f5e2a8a0ffc1e303fe08ec32e4a3d955e142c55549418722250447fc8ff0e4128ae7d3820d20a9289e0c1816f02e200fc4674523828a148a494c18f010e1ed2487c36d13f50d9e1b389fa847b125c01140d9a956036201ecb4916522d7c01e8ae482eb14f40ba4177925208f40bb90f107ba442211ec90f07b608f250ac3e123c114b67d48f41041a41921b7c21304323c4a133c38f034109568c1836e84a314b4515424f84a2093c12a82671e51252670689491c7d280e04181450811031e3d8802f018e04a24a3c047232a134420a47eba1be251c7c8470b9492290451e8a4b007a29121b7c70b0fd62c0a1b6c36d06de2852306c60d16052656549899505d63bba4fec0df07090ce6262833891971dbc93993b290bf155c3f8483181020902367c76f0ece2f32210cb091e0d0fd650989fb064e280a132c4210a7a14bc513422b88c60fd204cc7510d9d025604c8095048a4be404c809525d250c2055c8cb0dc50266122809904560994055409990be20c404a8333044a015404c485f848a02ac42f822b04cb01bc41880952936142c3369438815701bc04a917f0446217c05582652935026611294370eba026242fc2230dd109961bc826504b520c604a824500de2072367c6230d8113de3a8862288cf13b499b435795fe1a345b5425d90be471a12dce630d9e399a125c0250161040e27b8102835b01740fe40ab9c5a099484c40958156025490c92b717b2092a04ac1ad015609f404b825b048a3c9c95e92510e961d4c04a822b0bce20c4323837f057e0d5a101c393051e46cc02c820283bb3d4479582e11ce902ae0d6827d012e096c122846725321dd4055828700aa27f41c281a9124a2204467804104b902ae32281ad04fa025c1228293250e02ac0ee825c93fb091402a928513fa06b412ec031095e09724fed2e908cf09140d68f27014609f404b839313fa06bc5d5856d1102119a5d5c25b0a4e09141be46e58ee61b924fec245035a3c9c12d837f0a4f06bc05180690a4d080e32e82028f5706940d1898889df05cc27746ed89820cfa11cc33f098a49a20d6c1ad048a1bb412541ad835a1f3c11c45c58f561afc2e24239835a191413e809704b6091411c8041043e088c4698631004a007c0c48197070a24f6438812884bf27f45b54239848a096c1bf838500ce08e413e809710e206b412d8245070a06a41bf834b02d619a46f0917f08220f9412f48eb9966152c1f2865598ae24f4a4f8f9284bb19545ab825d11d639241ef8e4e96cf3d941f38f6891d70f944754b5796ae3d8c1ef8f6896af0f941eb8f709193069c46e873f11912cae2998b60853714b429c8b66835b09140d6829b0ddb010410f828f012a07821bcd39f178d0a6e0d6825b048a3fec14d8b2b06f248fc3764b2b96560a6c12281ad04fa025c12d837f0472010403387b100212cae5d581ac853701bc5958245035a096c1be834717562d5c93a829a96af07cc0d6806f17560914595829b8dd22cec5ab832705352eae126825a8a3314642704b9b89c2155420c4b978ac211a25cac4e107412e4e068924696af50945c7826516ad2e3e71686cd1c612e0e613841296af4e7c84c4b25898a130c8834b09897612f425b910e94e308fc1e746c18d821af42e2452784fa025c1c9823906961ec40d042638e0e051429341ad835a1ba419981ad80de091459d8de1035a4ca436a917e835b01bc1228b3b04b60884805917f0a1614241318b3d024a0e7c0d6838484c7098c5b4425f84be381a32ace4d04ba0a9e7c78f6707b23dba14dc9a5054e2c92131c2a7136d09861a5837c84b7096c12282612449077602081dd012a234c149801f2549098612d804114e2088c12281e1161202545ab826304c21954738867f05ce2c0414d8ac894e32e4c122825b1ff62e0c020821f03c24d742d591f3171e0f64538826521d12e4e1308263048a096c7fd8b9326ba01040f085ab23e64a0a5c9c21f04b52e3e85f82651c712e0e85882651c6d2d5e12d87a916ad2dee03e80b096af2d5c13290e921620f9486f4b579c8638dc1f28e3e9683412c1f29050962f2c5c5a090eb0da243725a0c6cf0daa438259bc74f0ec2199a155c2ab215e0f7c85440eba52a03aa538ca711c852c5e82c90550d9a414258ac4110cd10e6e1cc839b21692c4e917867e96171dd4333922f0455195613082630caa39c41738b028cab098c130865496132c2413182611c652c26710826520ad2ace3b98730954f19a44e24a9d832206240b64a93932a39fa542c0571ed632fa53ad05905ea3aa2538cf231c6d255e4ab90d284b7096c8eb476380fa1d8a535c127023e0682533c2f51c8d2996334881c9467)) (q (ReplayFast.packedGroup 6 0x7d4144487f83ea21fa155cf6b236a32a2102c87f040904d61558135215933b600b87cba73616dc3e54ce7a7c207f414380d110fd24364868f6499c70e3c1624ce184662f3a1a6c381071e0d32668c0311a724d740264cc9958a500a1a6c1a1069a1602593d4ff13792b160968ac48f6f1edc96e8bce958b2c9c7b585ab158933160c4859691f723ec1634cbb82aa055c6fa4cafa9b2492c2838a9698fb054c0ab8ec6979f16241464289851221fa5e0cbc1179d092e8fe869d049603f22b2cc970aca31f2654d337238e500a593c12d1ed61edc593828c993f0a341f841b9851e1edc14687590ea6162406581b8993b16248d94c8d8c7e0e02525d2310eba171222ec38f056d0b0e2669230856f117416182b6909f267c0fe884f00b210f222ec45d056d279e525853d13cd2f46227844d13152ed62b4935e8d9f1b3c3b5877117a1237e05488de941732342cf44d394160cd20b1c25909a6142427d8bb482830504162415f82c6057c0d04b2b82a239a2518c7fd238e0cd22e2c10f09e61d242e2494996562db2299ca310a6628922e2c7510eb2171228fc0d50a3d0b6e4a48b6685af135c0b982d88547327416b82db05450b5e82082d71f253276870902305be3d6264dc7510eb21d742e2426784ce0b2212cc4d304b1309e7ad8e7702a638124abc957184e3e0c1798e7e8d431a8451c4a73941a498233bca730cee2c0a5b9d51916e5326657c8b1d064e2d4a194c32914ad324636886d51cdd323e12f8afe99071dbc36b4c8199020bb416a8e9899033b2c16990288df71bec3984007800e06840ca80a9005d1b0636091ba929b25342278c7c8d8701f43614c7f81961d6a519ca33134131f699e89788f1b17ac3c64929832e24a2637c70106f92fde16d82f31d2d17f63a885fc978314dc5e04395872a37b20e8c5d517ee07420fdc64503f531a679782d51ed9319680a8f4105be41a262bcc2104e91e2e32288d288db17543c5917083372c0c236819a98a341ec366907e8cbb197451c43d387a638c21e5cf6b079530de62b90169303011c34e4947986e3142350c981150d066e0cd8b028797269c1e58d2b0bee0c7a327c64f015e0a5234dc9470825167e350859f0d352e3e5c78e3498c70bc48274c5d856213b262dd0a71e9e0bd416f8eb900d6406a62bd08b05be3d1262ac53713ad30de61b8f5905ce3e4a53aca751e7d31467a4905105e2426a627c0cf059531369e1817307890946232853904a1312e16e901e989340f477d82dd1f1910862108b08877f0efc874423f847e0f4261dc567083124b649683e122e925261f28f7e8fd72ccc1b28b6c83af1fac0eb8948986b437c86e86592195309e178951e92af255c7ab4b9ba4060b625abc4a3097a3a025a4cb49229a12947854b49894612f477a42579f0a3a0c2588f9283af09b40eb424f84ae093a486d0fb05be40aa237c20d21c50c4e189834903410b6616c846e91e32e6c209423fa43a08fa376c4d9184e135a14fc095053d190697483ed03b6200a04cc75901310a7e04b88f1053e2432067c0cf16910cfe32085fc847308e419f84c30dd90a9e5ab82a6984b08247e74c17984a290a5fecbfd182d30ce60e91f083d707ac13a4c319cfa3de41708f32985b0a44928434f94ee0b2c1a7827684cf034c0678267058d309e28e849a984b2c0414f8ac8984708f432a4beb83b64af41f64acb97d62b2c7ae41ab835631d21b9c3731609017e02f81c30e41307e5d282ca983b307483283d720dd30761ef83e520b52ff63048bfd16dd276e4ed821704123efa60bcbfd14bd304e8668e5b02a23ba2314c629272d304673081511df5301e923802297ff13145ff471f8e3e055c64e4c03a2123bf4262915897070aa44db4ad595aa295a220c43f088128b602b91ee94331d443a386e28d071d643a98683113d2726653809f083210245c145218816148228cc4130a321062243c4871391110e50c8443145930060e080d7190608dc0174923924647ea0fdc1fb10fd2ff6303860314c10a469f0805527be028c1484bf588b6157a5f9d0e11d86130c86d423d893a08f25f5cbeb05de0b5c7514beba04a0b747634be99f92084488442658b060992485c10d29791b9e3b586e687d306241f441b5830606d23aac1a90ea90db61b6890a964b12f45924915889e24520bdc68102f51e8e3b687a291a74f644694733812a1cca4e7c09519011ede5f387b6855f025415742ad812a0ab2470c045139d1b3e3b686ce8e070e4c47041418e0605025f3d491048d2f862bb9350833f06dc0cf47cd8ede1f325efc76d27551e1625887848c9b0e4c3264a3b812a28ea434d2e910d11236226848c8d131db4344430b84d60c2a24ac0d509292f5e1b28d0083b702540ed4b7585de0bc475d442189661082584cbd716122dd25eec1a924c628025ebd107221a130c76944a189423aac252906086532c741948b52979b01f40408698884312e421044a1894212ec7584ad195a2295a4cac99527a9102620984090a9e106248fc015123d25364a68b6c978f29641db8a5497772b6c3898ae28f6b27843b58b7286370c7418d87b4977309d45d28242976353245094bab8286220a4e7c9cf1ac51bb625586ed22092e9613a834704f5253657f8371141d0d5e1ab8b6c8a5314a4265894c96bf09bca354b4981a6068259cc0371653) (q (ReplayFast.packedGroup 6 0xa4609f82910c810f1e0038385023e30ec05c88c480371d2400d40c5a66e0a543279452800f031400382ca8603111c47142cb8ad2235a160c7b110ae04a2041c2cb010618fa0fec6e90b5e04a4084810f021a0b2412a80271a76316c4ca8cb30cb21f6c5d940c580de0eb495d81fd05821344031827b04ea3ff4561875d0e9e1d843ab80c48107018c034891103861ebc0419371071e1a62160c007035e04a4086810f25d201bc374822b03fa01a4031849d2956104413a84d518020f1c4b482c083fb0c0407892e900de07f403481af017a0a7c43a430183fa001c49942c1861a0c0432a89e705810a8e69e893a83fb4ba40378007093a02e4208846308160a8c0c78199021e046c08688230dd205cc511865503fa45fc62486b313d50a8e231845b082202e400381af0dd204a407884cf0d7e21dc4628bb70545231603781af25d20df41c781a1053e04fa35fd44323e61afc918487b8daa52c2405c32716411bd66bc8fb8800f01a4003806300de4ba4223893e8a27172c28946979432334c1c046078a423e6c2e88f9c8a43173c2e585c91f3d001e092800685471cdc0eb85f5054634444f891cd0a4117d639b8a8f13d6454c8aa871b21b516fe5d289ff17710aee15d8f388a8b054c2a245138d9a1a5a003c06f244e001a241ca4d0a25001e0038483023e16fa27ec2d9149a13f22dfc06f082209ec9748d790ae31c0c1f6448380de489c2414513a28a456477e88b51f1d120e241851281b3104406c4513800e047c2b88567070a144c1c0457180de4ba42234513899601a40d78bbd01b1120e003856708eb0e145d28380852301bc1484301861a3bec7c69151101640f2148d3df24a60a4438185b51061094e1298be11f29094e10b82111e3907f662482530581001e003818300de07f426a811f066a4fac18081430ae211d20a1c06f00d206bc2428d4d10ea220c8d4814301022b146f3447589aa060c23a806f244e122416c822b10f6144a160c655149a456477e8f8f207e1944060897f1149001e003806f03fa489c26a8069023e0cd49f583010ae2120c24285bf11fe1c8438181bf11060b040a1837c8b7f06bc0e182cb069229122b8c1af0aba1c34037922709aa127497484890a2615c4526894522b23bf47c7891d207d15c6244806f25d2195465986f5176611d42b84513a44e4ba462489450c0e0c32202c03115250f1e92985f519ce0a42003c06f03fa489c26a8069023e06bc19a93eb070a0e0428985ab0b662ef41e38405090a001c6a6451389aa0e041c2806f244e08ac5de8405090a144c2dd81bf0b7e24d2202c4d5080a01bc974848917562312202c40508e92eae510865510f523166248d05128912260e18475289507f626a8331023e07f40b9806f244e0b646714475835e12244628882800f2eac00341fd9432334c0378a191fe213540b98cd5244e018c1c2838125b62ef40fe8bed1a72120c24084851a0a11d444182370bc5341632a8d05197934e6037806325b607f40b981af1a7202f478c8cbd014a1c2a5f6ccd5093a2fb469cc1af25d234e405e4d3d9f2a082c7f04d3b949a251484b49f387be42da4f8c9f113e534e605282cc827f050c09f4ce384f634a25dec38f132202ea27ed0c721d23d7427e8e42976f09ec51146079e062ecc30387da944328a45de8503176e28845d64bb3861a181c5d94c49989229348a84bb39766140c5e545718a1615c2511c095156915c62b885311445284ea678a129327264c4d046fb936a26dc29789bc8bfb1cc42fe86fa985700942428a4889df3534277490f812a2a8a035c2a300d603fa1b9c373121d2f963578be5185519ee671867a9a5302545434d15a0d20b7c80a4b7f8ae615dc2bc8b7e99ef153c9aa4cbb853a2b8a5f6cee9227a3df47ea84e320692f861048fe0979b345457f499b8af6266a22ec39108ba095467b4bc19a56318c58149939326290a561cbcd10ad29d61438b7a88df3ef42378f5a946b438486a84b11d850b8e6948a7505ce0b8c7cc4a2f857a32ea116c2110459192664d86488d9f160c3674a1b8ef63dd2488c1c314351c1e3b3950480cb01941ad45298e0e14a23d7c1af0f5d04ce254813287170e2c5f048cb8a0e2442299c50b11950de6191837884a32fb4128853293e72b0c55b853713e528a65e08a2f146a14bc5144c139a6a055c0aa8df09793233c0b749eb951e27ac29e8a8a97832f0429e85311791108e2118c129a6b3aa482981531c410d9e5798367150d349e6b1806b021a0d425bac2a1135529d67ad82eb21cd287e53a8d2716ea287c73b4b7585ce0b947454a7594ea2dd47a882f31ce9326e3a48c9a9a2b069c4d04c6398c6345417382eb1ead34aea8d8d2b2a39318e68a8c631e8934ae36886d5227d23f60d388fc9a5345dc8294d2785d20b8c1758eca9a472c0c640cc8126fd3486494831898a3314483b4d1fa1424254366909c9a3b0adc5d8cb171605255606782c481ff255407f94a11d052d5e5d88b02894b2d5c7c584a51d15344e7628f5b05ea439a688d0db22aa0bc47c649559d8625547ac4437a36210dc32583d09a031a0406b8d00895f01542574d09a196433c36690d2909f46241a9884e9a0b0f9c6594d0191be227c8d84cfd894a12f486c4cbba2e600ba211ccbb084533ee0f38b7099eb3bec8aa84b1228533be056843a8513) (ReplayFast.packedGroup 6 0x49403480630102001c0d7802102ee4e5c1d985ad0b5e280c627837d1a0a0d9c115402184fa025c08f8703027e028c0378081004246d491f851f14620312067c2a500bf02046bc805f06620204073806f035e001c1489217076616ac9698c21023e049403192e9194e06841e7809f022e16fc202870b12a23c6202fc081000e0a446108069076606bc90b806f0b564b4c2d985af048a047c092806325d20cd402f829f032204fc1c18c4f04c23414067429f80de06bc04080070522485c1d98c210b5a04949748925013e2ee42028c16804347cc2d5944323e600842da85b707061712055c5e101550a4604081ba84b317542a689a8819f134c4a287492989020604080770726001c974806f019e4fbc56a819b0302308433e846314d9066e25c83e51bc5033e03793eb010302e40348081000e06bc067810f04b1033e64a80b900de06bc067819b021e46a46a68290833702e40348081000e06bc0cd810d04b31a74094419b8102033c037800725d21ba404a92051552197484b40cf817201bc97480cf021e4db443b86bb088e0e0a067c0cf048a02e403780690102001c0d792e90d3a04a4084810d0336465423185ab0b5e3e045c982c90dd225a453682608337020405c81af000e01a434e86e9035e04a4086806f031f095461940cf817206f4067810f26da21dc35d8382819f02e40d7808100c601a40de80c7000e308403792e90d3a4aec2d78b930046033c13b823315a9033e03780b9035e001c034869d1842008c0408129021a063c974826f0c9a2b52040c00704b2308403781af25d202e4092811f0766068422d8463082216bc2d98317070604fc0408095189e066c16c8a89151614142fa408184b2001c22d83b3062e16cc08f80b90b5e0e0c0d781a1027e10442318125184201bc974824504f609d40408883019e066e43b869704c232dc0cd42618caa120a12cc06f04b2047c05d8125035e09840c1813f012a0a7c0538290853f489409280b9000e4ba419a9205053e28f4554845f1bce2a146a6429f9f1e43741778efc85234ba414f829084c309841b942599ffa02e40d7811f0342096413a80811106034403780cf024a001c011840515f109667fe80b9035e047c0d0813f00de4aec2d78383189e04940118a3108c64aec2d58ca525d23ff40928245000e06bc56a849b04ee08cc44180bf04b2029c7f888351005096697480b3081209647268efd2686256c86e449b824a093400381af25d22b5461680a7081209649a18af8891317543034329872210241948d0288bb48d455944498c061b72204c7fb14dd0e0e00381af113229021b9d2e917d50c9672e8f97151d0c0648290491f3e0b7478642d78e5e31bc39b42c3864a2a42115d2e9016613f2003c007059601a4031800701ee08ac7fe88e48457001c37a8007023e02e403181af01ee01a40da806f25d219e407b856b060106ee03780828327137c0c991130ba244420c9c5c90b9644520a1c36d06e502866258f52810700c40bb4007800e065c0dd81930306028404f8857035e04a2003c193030606ec0d7806300d2050c0038391124a031c0408276800f050c03781bb00c6064c0c18007035e08ac370810f025203c442b80830306215c91186e9021e233412a8183093a0b0c22e82b720ae3e9c8258e212026415482c8d8115863fac2f583970cea179440642c380360b0c39b422b80de06ec003822b0dd24aec12a85ab194a30ca115c143032609ea0a1c19303060b5c1c8822b0286471a115c19303060b5c0dd81af124a04fc03180690722031c040806f03b2093c97486e904560e0c55a894685af01bc91282d6854b01bc15242d78376064c0378007035e025416b811b0812068433e8a388813064c31f42d785ae2a1a1b9c373150d0e0e1c180950d410e0e526836720a90bbe1778366869b0c6418e85f925a5064e1c181bb0326018c0d78197013e04a47fe8856832706bc0c9875d0e9e1d843ab81991b420d320c9c1af017a0e0c7fe806900c6064c0dd80070d32031c5788c8d081a13621c1c193000e0e0c1c8810d017610221c1c38300d2018c0c981bb035e02f4a55809f0252215c48881c108910e0e03780690326001c0d792e91b3a02ec1f68be70c9a1ec4293808507420e0a204cc3b0709064e0c9806f1af24aec2d681bd027e01a4031800708b6280c1d08380878f082c7e541939af2116c03781930322063c00392e9088e04fc44c837d07022e5413a41bb823e06ec00383c700de06bc95d85ad27d6068405d8ca7013e10220ddc3c7037a049400384d701aa220c04081bb00de09dc91241bb845606ec1c08007024a2bc20ddc1bb078e01bc95d85ad1722049400384d7023e06bc1c78377034202ec4e441bb878e01bc95d8125000e135c0de806300d205142d780d5093606440c9814300de06ec19a43c7878e09ec09283c704ea122400384d7035e02f405285188913049400384d7078e09d426c8489023e06bc05c80bb0eba1d3c3b0941307420d32244c2751322147406a87888377049400384d709b201bc08f81af25d24fac0d0851d03761cb41c08447027d0f1e11583c68377135c9f58ff11ae606ea1e3c3c70ae2049408f83310722060c0378007093a4ba426b86f70286122416c8a4d128a3bf486e8e63207e3e3c06091648ae30f1c037811f25d215c431fc18300de)))) (q (q (ReplayFast.packedGroup 6 0x324a2e5c27d195117160218070890b3c2c2428edb07ca3c02242c5f51dde17849748bd90b9601040de85df184210442f284591e1a4f2c50687911dc2510c8f985c50062015c3709231090a09bc6c7890718023b2c0b8888f06b20ada2fad3330bc117962f28f0a8bc33c2c2f085ef87ce3c022f0cf0b000e2f642f082231dde17bc75d8f0109061b5492545ef800e4d7423487d719723b842f2c3df1e01178678580311dc20f649138eda8b9748942e58f0b0446001c37480951676180c55045cba44a088c75d92e917b202549e58b131b1e26322e2cdfb1e16196c2e480951d2a35ac44591ad19b207a413e84911d2516ee20683528b67184c03c82ef04b20fec20885371e0d165e1688000828305cc47d8ce502810e763be839c8ae30cb4163456b832206240b5454d8ea634c430d426584ca281a293c53d18a9147e61587510eb2188c64d451d95d62e8a28cca112a0225e227bc4f709e5145e00394d929de140492544fd966e0e4c26fc00707e112866f1871b1bb9126e59b83f0893308ec0f18224891713bc24b448386661ba21a8c6e9000e0ccc1a8847b9e4e0dbe3bc93cb0dc50d46566811f06de0d42238c80f00f24ff2231c007048e19ba22fc00700fa328a1d2ccb9272d0dbe1ba93da867316b49fa430786de14b2182c14509310abe50f8b02855b4224714904f21163abc4f79080850b24c49214283800e036424c4281a64a22ea0f8c189032e04a20f7c3a502c5053e04a890f0a162a7a0a6d24b0eca325a04cc92901320c7a04fc2ed06710006823800120720f9c820408f848e33ba03ac0071631000682380751f4a000479e8209029a40bc20590491c3e40cc32d896e80eb411c2319049011e01d4819861300023cf482382170616387a03ac075081640e405a8e1e811f000479e9047042e173c04a902f005a1f048f4880f07b240cc818904707c617b481c4075a08e01d481783d92062053c0184075a08e412402a81e300023cf46798cf1008601c4110901d1c3e196c10b85cf012a00d402582fd088e0c2c3e287c10da61b2430786110f3a1f843a2808f013e1f6403a8284829f088482390490cb601540008f3d042e17ec1e884ed280609f415687df0f7e012c70f400380aa01c2000c001000641241378fe90c2a387c8238715139e3e944458491235a17ba001d0471ff6053a000c0012052117c80e8003012a076c54382e51d4e40dc82390490cb62a849e5867f26764eea001c0012052117c80e8095150e0b94753930f208e41242d6865b154228345858a95241d000670f8001205202d481c9047048a000c0a7d02f029b0f948204003a08e30842058411209240cc82285c90cb6184c03c880f1116224c8d7879d08f610e481d84cf1d4d0006823845f203a086c82382452052117c80e8cf319e20004238821f055e3e943ee87e30fca17ac8cb879d111222540f781f105020a0c18283072092172432d89cf0006182c308814d029d11c6913902f208e0104038805707b240c2000c2450016000404787970fbe0abe82382af08c7196c824414f829e1b4c915445f844600c4820903107be411a223c9a906161efc2d094228883190497c443793d20dc452144058eea3c9a1f6c0791b964c5c983438397ee4e9c75d437395e6145c57e4367843e09ea1a6c0ef23c90ca622b84e085df00d464580e6854b4fc498b8cda854700fc094429f9276253c151429592c61b543688f9c852316bc2d58aac84c305c405189ec845705cc9e19382840306c445b40eb8cea030407541fd90aa4a4a0ddc45701d906be0d7877114fd06be53d876d14f906ae2828bd6833f282c4bd419d93a210da0cdc27504f608dc1c04199803a0054038c00700e105fe2a3848111b6165c3a89124827f13ec5ae40e7806a45c206cc017003e01c2067c3c30c9102f638c859f1832032205ccdf314ce3812051c0a31bee3042051cec31c7e054c86d409f8cb60ab2040c4d50822135a037c04f033d01a65af838480c717ac0f84021a5ce17f2003c06f00420e3c1c8806326e2001c974812500ee4fbc12a83292802333c683819b1606060416f8c2118a5018e0108199035e04a403793ea804301a40318021000e06bc05c809f023603bc0408a27124e05742dd85b3194e06541d98176813f001c06783b30b5601bc01085b31102080406f85ad184202e405181af25d202cc05e94a310d225a4401809f032a110406c899508e228da05cc0630042001c0d780b901ce1a640bf815d144d039e0678021000e0ecc20885b3171a249a067c1af014601bc094810d0dd2095405dc0311865028e01080bb024a01bc00381af25d202f404f80a3019e0ecc61085ad07da03660d592d4819f06ec05dc11f00de008497480bb088e2202062c509160502060b38ac102bd008601080810339025e39f86d8804306bc04092170041017e250848a804300843748021012e01bc01081af000e01a434e8129021a043c084808125d2020c61083b30b5e16cc0fe8267248e017a04bc06f00d2018c0408007035e4ba40cb809f014a04a4488808301fa0d3461083b3019a4f7c12a8ad512d216ac013917b0a1213ec43b8a7880bf03647c3402180be047c0378081000e033c13e80a30e06025c09f80c5066200840bb83b30b5616b49298ff110620a52062c0cf04fa025c08f8703027e028c02f806f244a) (ReplayFast.packedGroup 6 0x91c27780c105e6276c340920302e6035c245944b120e29dc18984cb258219ac03f88df016103a610380310436010c1ed91950c823c62060c207041e00c42778211024a07a42ed8043167e206439e84bd009e0304104821b01d23e2426e8afa81d3001c123868101ae051a060c095000e091c78f88b510b200e417a8fdd0f8a488407480bf01823e8c3408147920e264a027c077040e083c59f873d042204940f485db103212f4021812700620254003804f1e3e22d442c803905ea3f743e2922101d203047d184ef2406512c0a386ee848329dc377404f8412083c59f82070fea013c120827503b60a3c220424180ee08441078207024a07a42ed8b3f0fea00cc2d785ad0e7a206425e80070ec617bc15d824101b2307a027c211041e081c09281e90bb600cc0188b3f0436013c10481b7168e171c39e8819097a0e646598f3901821b4c07487190f4a094c3c08079081e281215dc337068e0aea2f7c077041e1d8c3fa8211024a07a42ed8127012a276c13d815104824a5c4f645db840e3b5c913949883d3083c0928211074e07a460185a7897212ec24241e9840e083c0928211006207a476f83d71df907a61038211006207a439e83d7043507a6103820f008200ec1d385d3042200c404a80070756203440b91ad0f5a1e7c2d385ef0e0a09342ed83d71fbe455c0f4900c8bb73f3c89381e92005174e2e38d3f0ded086e6128f70841f081c4b492270436083c10380ba8437081c10880311f663f2c7e783d712a5084610882170436081c01885d30422085c1038f1b1f9a0f649138fc88ba70f7c1f28f151f562cfc7e244fd835206d2250c26d235507860e0802f046e07821adc0770e921d443ac835b18fd0a4610e829103bd12660038c96841b083476342fb896a1bd2106c20d09423b02106c2fb1cee126475e80071d92102c2088df31d7e3b1412c8207041a12bc74742fb9d8e12847608ec90cb6172404a84991d7a001c2058bd91d7e3a3c40782110bd622348d3860b05f61212250c3e71d85126e8d691970459126676383e51d850fb625f848487271c444cb438f84621eda1aac00715a10a06140843f09d611445a84281887e13ac113c007136107b60038a9683c708c41aa81910501062e14a8bd31e910606033806d126101de0038393093606040f1800707260ccc03b8b37175106060f1800703021d3c0c5875d072613f41998077166e492c4df850b24625024a6c41e3800e0e4c24d84990302078c59b82271842001c1c9874f0eba212437594d903da492a113c333000e0e4c92581811842001c1c9874f109253640f6c50b00ed078e913818183c606041f2807683c706040f18227198e30341c9838f282235f404a87610e9e377433385d307da1c340f6919d0836001c5cb841287db078c1c78d1b056e06040f18227198e37741c9838f282235f46068d1b012a052c25083ec8477001c2344227844e08ec13f809503c60e4c13b8a828723019c036802e85fb176c01b91710f8247a43de91ad0eca0bf20f1c7610e9e078c63b86670722088c9f5439187220e4c68193ef029b001c0a641e39bc61e446658ce90476078c0e2820905be04941128a428f23378c0c0879118ee30fc3cbc0951e611e460c08c0d006e025411d838f0f2209bc6ee8cc70ba607a43e891ad0f3a222c9f887e919b51e4604a83911722340c9f7898c8f1305544f647658f0e0a8466c475785aa4fca0abcc9b149105560aa8ec91bf2055c78247539fee03923a2c50112ed10e6136861300f246ac98b843882ab1d140aa81511cd51d16722815321c917d62fa815502a6390a2facb2b21c5138638d862d1832167a05ec5d1017912ae20c841708b213821b0c5f506c2130c2559148892b001c58c84950ddd1cee5728a63053a26f2397c3d50f162b4238fcb09164a10842609154896f2fcc25e84b721cd1c2e05a8b288e0b2c6409a42fb8d9a3b0a17bc2fb05ee036c5fd40978e76025a381c04300051bd636685130b46182a371c00717b11b5600f801700e11b4e060867528bd0a160c1828484b3175412c46c98ba6203a359c0171855121e2db84868cfb1ddc33e434d82120d3202cc05914e90d3e00388fc81a7034c1a740658e0a0192243c5af090d070e0e18d0085370a6c4a4469784da1c7a33ec6ff2a1119e60d893468cbb060c0d48bc88c9b03dc500464b941a1e42320c41109a918fe02384cf2535188e3d986231d1612ac7c546238952130c7404437886e298a30dcc131a6a38bc0a88eb48abf227c2af461589e613c42fb83ce8c2306a447143c7878e3da2307c49d180d17f617a91128ae313ac1d941898c96157c8da8a650c96157c8da81890cd20fc20c4c6690c9610d41e1855f236a06241da85fb0bee120c2d58223024a26fc64b8571152e0ecc6114571992e492c4df85b70caa03fc2b88377164e363c275868d0bf9062632591b1032e06242d5869b025117f6a7794d924961fcc0a68be48bf30ff420a45f586c233d22f7c0330872054400680e4890b3c042428edb07ca3c2a2f2c42723e512162428dfa8b6721dc26593d2890b3c2c24285ef1ddd12162f284851d163c342fa89a90f7a46bc1358f0b0b9e16ca2fac0070be9096603c89a904b225b22fac4851d163c2c103820d095e3a4a12cc61304d60bbc29b82588bcb102c77245e1911622548d787c72346)) (q (ReplayFast.packedGroup 6 0x219445281530066174441080eb0b4a18cc0e684a1048a505429d43ab8b160ca42d884b52236219c43188650f8e2244452859b0676194429d861f11a218ca1d0c26d0b1a170c2c583a10d1e0f9431d43a1865216c420784cb0b820eac1d043f7819a359a1d5c579239620a43e3879f065216c401a826b1bb23284239801886530ca434783ab0b821504207863887570ca434785792396209441f8477093a1edc1d0cc210c010ca601b88ae84db16341fb826d065200dc2e883ab1026218c88d83a1081a36f41f28dd2874317443c88d770ba21e441f28d7e865309b41fb858d07420ca421c840b082235ec38c911b10c6219444888a5067632d423f8d771afe1b34a03859f19ba0bcc4688d0e88ff16341fb826d07420ca4208840b1af6446c43288a510c6224438c8439185e133c6108d7f18c235dc13587390a2510e619483a104da0fdc2c684391ae211dc41e8861223610446bd443988160ca61d0858d07ee349421c83a11a4a09b41fb858d0af215dc23f8d370e32446c4318891067632b425f83290cfa0ff45c2848116f912fe25f83fd0af215cc5bf848116f112fe04286210aea15dc2b9929f175a2f0c933936c88ff0e843e844399a5e15043d943a184da16341fb85d10af2184c8e58829235e1e7c3e3888b08720e8462c826b12e226a4154862a874309b42c683f70af2472c4128863223610e469b83ef0aea15cc25f83a10ad2153c2ad8bc3144a2e1c38d845908b634345df847f13ae2adc137812d15d912fe2bc8575097e152422b8b76897f15e42ba857316f22e7422c845b0aaa2e8c4e68ba70c4e1c6c5558d0d04de04b428e4439882215e48e5882510c6446c41f84770ba236b425f8c711842133c61e8033087234647fd8579239646bc44588290fa6184c122826f1aaa18ac66182a1113512fe2bc91cb10521f1c3cf803504d637646508c3d08e7052c31f426d87ee16342bc849d08e609b43d78d371842102c63887b71af509b61fb858d097e09b43c08411019a1efc3e8c40d1a491efe24e85790c26472c8d7888b0f6e31646b384a11a191ede8e588290f8e1744135911c8f0309b43c084bd082230a23c0c4111a6509b624e85d10af200dc26284b918720334136840d1aee472c8ce8d550f0220a438d82a90f8e345c0168d6718d909b6135826d18da359c68b44bf882212fc01b84b9115e36a225fcd33094634ba23fc627011a277a239c58d07ee12d425f8719093a17442bc8d331842102c6368d7704d646721fbc5790aea1edc6a1847f093a308463d840b1b0a377c03c847307ed150e03c85790aea440c2a1447f8f6e350c2058d850f7e177c6ef847f18f51efe03c87b71a8616342bc857507ee209441f886308ee36d46588c450a8610446eb47b79b920f946ef47b3881a34da3d7c4b918f1150e2ba85730a851e962ba8573057212fc46c47919072477c6ea478b94ba0a7456f458d9bd2306c6f285c9012a196c2c68d4907ca373a3c0d1cb23361b222c6c58d0af2102c4778d888ecb1bcc59846518e3212d43284763841a33f451a44b7896e08323a8c03911410d6e00382470b1208cc3a840b1800e20dc3be9299016109c60388271048e2f64a71835b1a411d8676683df1dad1d7e003824701ea046c12940a98352001c123819700a202a449e475d800e091c036806704a51d6e0038247085a015c12947518f62068209fcc990a1204fa3a7caf916aa2d2c5a68b2d0e2e2c721eac00707a90a8e08781a90546094a296c73d0e4512a634690a486c30154112421984320d843ea8484878f3d0c7a385111e9507760ee83c7090a125616e8000878f0b7c4764343825e0d0a183c9ed0346263a10cc36119ea12142548ef0842714b418383c68417084c10582191fc5084e7cd82131e4101de03b84948e9b01dc535446380ee118a39ec07712c11b0e03b86c28e2301dc4c046f580ee2552377c0771585057e03b815e849701dc125423f80ee08fa063c077018d1b4e03b8a70835b01dc0d6405d80ee01720cac07703291a7603b875e877b01dc1de469980ee1d6a337c0770e9919ae03b86ee8c8301dc34e45ef80ee46a22edc0770d31034603b80d08b7301dc337458180ee19aa292c0770b71130603b8580834301dc0d04465a7121204292425184a236fc2328ba10a7a2e720d2c53d034a361c900815a87db13041f642d185a20ba47518e9b07b23a722e3c2eb0909146e03b86c3048511065e8898908a229ea1ccc00710390cde19886b9286e001c7938cd710390c6e1fe835286270cc428d42e1a61a182a120c01504810af61ba8231057a09ca0f1c37503c50af610e81d503a60e3a15dc0770d86031a129c07703522872120c02519c1086e0d887c8842321fc469420f802e0af418d4209881e3e1a0f4c04300e9051e03b8041000e091c0d480e9023621c4361827681d3001c1238bdc809f01dc10380070422083c092812703d2176c0278a4f2226010469f85af028e03a44c982e105e640b412090ae81d3010400380e8828f07a4103820f009e2fa410881250bb6444c25e8a4f0082049c0038077222631041ea83f105c20bcc26b902d215e480c0b980d70b120c4a027c207041e2cfc1088125009e32cc0608043000e3104074c0d90f1503060038992809f01dc1088207041e04940f485db167e1cf40278043103203a40938031000e) (q (ReplayFast.packedGroup 6 0x41dc2038e2c81cb418c12286530d92222c8cb91ad25d22f647d780e5212e08b47f740e584de42648288e2d0082091401381df0cd20d9c84b93cb1f5e1724a1b81b70bd6257498a80e520c6101c1cb803720ee184c0c486c91abe052c4458b5710f21a1484d40e5804e102c049841120ee32c484a909b0266423202fc041004e077c13790511c5a06f41228067028e534c11881e11262159405f870d249218b406b80cb11260e8c04992210066054402f80e4880f418c2069095037a009c6198057084e17941e594430b6a292c0b990190a5a0e8c453909a8313418c01b86130b0a425a004ce2d212e420c0138661016a0024003898b2576248a004c2072876001c8418043004e00244b391948013106c84190970cc238b405a8095132e010c013919507ba41b402b857113be002483b91b5031216744ce8ca51e92033c5ec84071396215c13780648013010c20083fd081e19344ec80092129151e01f80fc81db03b44e244e18bda41da232c411081611921cac39502210c6e18d8468845f08bc98e8c88810b151c04244dd821e4c1225fc27b058512c617a82e90b1911e60b9808084db10b413640d581aa4bc2221c643163d0bee367858e85e70bac2cb42e18f3a48840a98752856b1b0c64e42ad842e173c17042a592d6491a0e8c75f09f9019604981d1184251dc032861b0cd24a445084065984251dc24e85df012a024c02183a3081e159c2ad84cb055a01947198e311c4238d45c7865b05e61382032c669006601945c4905920ae41342e8870a80cb060c0a889ed0886285c03882b7129a24c4032855e83a302541d18f451c063cfc13d815103b627b40b8856327b6103c00391b1130d02767178e271c6638ac7168e310c2614444e7888b235e11e415a84db09ba106ca218e248127024c1228ffb2651024e205858d0746024c719907d00661044152909f02a632843cd879d112e1f1442c8f4f21464264a03901b01ae1a0491385a90592087c4d34093882216341d185d1012638bc83c80330c2602747a582f503a2032632d909c813b184c84e8d1f0cb6273c594888d0166469c5ec804f0cc63ec2049c0c91c4e024c3cf88950b3d024e0a980330986231c04980b3001a02747a182f52391027602185df17b241ec628804f1f5a196c2f5809c81931c642e880c911262254448888d0f3a1f1c44b91a710b20bec0a9849f8066328217dc7190ba2380c7188e2d0cb618bc17d42a587460a947159091211e260c83a809512f90a961d180c309620a9484f8e3320fa02540198153097d0a961d184b1054a4ca445a859a854b0e8c3d485d1054a427471790790cb600cc59480b317b21e347d842a58ba219cc38c82a51c4e03244208bda854b1c642e884b1018600cc0a982a513de3fec2d2849f209a09bc7f645a58f2a222c650859f8f26196c83d459b8746030c9948f4b1c0624dc7a18033097d16361d184112142429c2058e35214a41fc01981530c2602542c2cca10f3e22544e7447b8e06013a1d1cdf10b0a0e8c23d8eae8b17001c12343a3887e0e8a2c2ceab1d6e0f94759447b9d6e3ae42e4840b08223ab475a861308f6081c12c8e75043e3a3432d89cf0bd622348d3860b090a1b34759447b9d72104475a840b1d5a001c257804f04b2489c73a40038006013a1d1ceb71d5e0f9c75942c3800e11ec04a8aa30b1602544c780df153e069c51c8585087e18243e683a3076a2a446a68a9b05861c4a2c5c0950b0a3c9c2c58461153d162e2c2843f012a27b41838aa3147218243e683b505864c0438986a3157916163348f268af311348024309830a0c222bbc78b136d15d667c8884892f125c4d38172813b1744305888723d202743c94573800e11022aac5bb08d1153e71183e51c610f262fb83c90d6600ba21ec0510879075e13d81d68a8b3a0c2628f928a87008c64c453b8a762d4c2858b4e8a7714242828b6a818b031430644678a7613fc233454182420aea29dc4670a062daa293c2b30001147604a827b02e21e2225fc49f0f2a3282250c5850a4e277429889e2890351d42278c8e85d30ba42e3405d80ba1e9c488802f034213b4066866f015e185223fccbb14c111de79383f104e708c41394363948627a41b18a5283af075c1304473a26e3f4c80391390e2a3962233cb590a162d72232cf49212a4264716825920ed115607b816280330064383443980324f72210c01910f910161ff84688757047c0928a9d0eb90cde3f6800707560cdc40e43ab875615b439b83ed02ba03bc07a85890bb50e4e1c9844f08a22afa1f6cb8d035205ac0c8875c866f1dd4a59866685871a845438337058628e21d5c7ed000e3c9c202873287430434129433b88422c2438f83ed1df50ca604a89ec84db18541e641cd88ce33220bfc0df23f902160bf8749010903ae8d7888b139d02163a38464803307340758019182a02142c684110816302422a8bf8839b03ac00c80850b1a104460484b5180903ae00c8bf1003230141f28c0e810b177400cc58d04da0e8431c8019096a162a00cc26d0b1a170c19485b1074218e438c87a50d1e021400c84cf075618042bc85752236218c448833b0c3e17cc39b8b7d0bf22e82042c3ab0c021c643d2868f0ae6130c2a2886311220cec30f808505e63fec137853a810b130c2a185c10e3215cc2a2886311220cec30f80850c42) (ReplayFast.packedGroup 6 0x133c021818300c6007402b805506c225cc5158a69150229e41db90c1217e1c6485d406380d6014c58b84d1099e010c0388737030603dc03380b50dde2c0c2918279049e0b8c4f68abb0a6e2b1a029c1f100ee014c00583cb0d7e2c5c0b98d2280a7001c029841108160834005806b012a018c05890dd21be028c71f90c30b92196c0198470816302c423485b3137d02c647a93cb26da119a047c09504c2207447a814e80c71b8c31882930d9611a2029c053219e27cc8654053801601ac33484eb0599002e02984110016438c00580530822023c20580c908b6116420d806b0306018c37190e91c86431c9ae91cb012a207441482770f3e1bbc1068c7d093d018e0218071040e0292005c04300a61044047840b0192197422b841b00d602ec00580630306025413d89ed02a608342678ae70a4627c2031c06b00a6102c208845908ae023c064845b0086106c05d800b075a391432e8183012a196c13d8abf13da2074298835326ba2ae42fd82628017010c047805308160324038820708b61164208841b0dc62cfc9ae80eb0b9202c47108e3b1c2a184c32d85eb139e222c4468c97232e46bc8d383f90c16002c193806281d7010c32e806b0306207413b86ef02aa1462058c0530086023c20580c90dc6106c20880bb0cba1164035818301623edc32d87151fea1bbc1068153142102c620d80b08177439472090c50163184c07591ca811f014c20d806b03061d643a5842b0852190c1cd808f113e104422b8671090e4b9c03286e3167e1bac05d8bb50162439472090bb218a3ef42e485e90c26472c0db9308817719c41cd90e91c86431c85e8fbf0c26472c0db85f1104e1ee42e890ea816309943018a28814b43a472190c721c609647ae408f875a01aa032c27b03b5014e334806b09d6014c03585df0086060c032869b099e1004052868301622e2c04740b180d6060c05a81e8814b244403392ba80cb014c59f8b170dd2177c0e2806b0086060c106947700ca348c05880bb081e285c5c48bcb089e2794052855f2956067205dc41509aa0ffc1fe80d70dbe512c46f83b081632b9c8688e3d21a6174401982ed0f0a432426581c3219a0ff4514405380d60eb402940a9800e0e4a029c04301620ff4207806b030602a40f4807111f2014c02a874b0c86495444f8ff113a2164c09980bb28ee11542174133a1b611bc18640bb84ca288461a40b98baa111a054c0b1081e01ac0c180a9016b019c05d40a9841a05c404a827b0152075c4f683e70be902c634d8571012a09ec5c4866903b62fd41c98957160102a60b88423065101de58b86e9055d01ae003806b095e08ac0c480a9041a308403b8737096e02d416c8cc101fe13bc0b180b108c210240a38f5c816b1cdc5238b1111aa11bc38c893880ef010c0358071045604cc093811f031202a46108411081e01dc50b84f10ec602c458189a3160e111468440b181fe255c0f7828102c501ae1158133024e06240548043232a16bc610806700d610445c48669037e025413d80b9132e02d44ab406b865a308425b83ab045a0b6403580b109de0b1c04a8273155108b604a827b151108ae09981270152010c8ca85af0b5630840f4805723e60884196935d045a12dc1d58af9016312dc39b82d91a2608ac1648267152e094401280b0845b1044334827b10390626099818903a30ccc0f44189815230840998331008646542d7815105920b640c48411037f2e24334809504f62a320c4c133008646542d58331106a02a461085af02a20b2416c8333022e335425b8a47161a10945874151866603620a3d0eb21c60bd40a341338dd204ca0a3c71909862c42099cc210152287c5d840a9808630840548125162e1ba407e80cb0f4102a602191950b5e3084054807100a204ca054c007008646542d78c210306049403380df023604cc58b86e90152004432e8b0308be10446318279049e261a099c1251a4e2c5c37487a081cb4e741df40a981520742064c057087902861068acb155e0f9405040ad815a07c2061c4d127e9027e061809e81771cf442b40b3869e107c507409d801227d450a83e720c9017e72e848480bb0b9c1728484805b32f45814027837e01542e2821f004e16ac04986e90822010c00483ad2652046c090802d04ea28f455484571ed64f4a016c1bf0d860aec0c8828708be115c02e8162804f024c2e282070822010c8ca8cb108164ca424e8523013a009c3778274804f1ba4004802d004e4e7c83e909f2122144455d40279352009c6288e9f20f500b614a83c71575009e309825901920c2a004c02700be00240598055017600b42e2820708c900b6013805f016602ec7a4800920c6425c84c8095124653341ec802d20da1f042f691e90d9241da05dc041138102ce059805f044a0b0a059c05f004e33aa004c00923c6418a02fc00701ca418c8f1805f1e9203948319099048a248c01687c123d202ec84b80b31412138205dc0bb00be089205dc0bb01cb017c0048465040e12bc4af40098cd20022059d09700be41b41ee908308ca30ca02fc05f01ca478c004906280bf38b4a66909721321724072824502663fbc137905100be02cc34b9095082210348318b3920ed04ce2e480270f0e222c24d89c71f5d039684c866925d2194c122802701ca102c0498bd920ee32c484b8faf21361e3484640e581ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef48d78035012a059c13c8225055a3dac2d08bee82cf456c1ef912b07ca445402b81e907ce450412381451f3e39c401a80950442049408f8127065a3f9c24285eb055a1424271800102e609b43a681810de905168ad916102ce088c13c86e902de429c02086e3037a0f941f383df222a45048958c2100ae10448af8ceb000e051495384610436461492541459842235c0de84671606269c12f8a13028a13720b7c3e52301059e8ad916100620f7c895415d8dd22982095c5d50f1d004e148801319d903ae61b80eb27c904760ee822b05d608b207bc267190103ce01e80df02ba0d7c57f80f310b6201c07b83511666047442f8b60823b47dc9ba82b125162c8a07bc11d007a15f406f8b6b01e6214c45c8aff02ba0d7c295856d16da48f4378816681e7037c07b80df01e62d3c095852b02de0d445998167117a52745ac846b0ff905be095855701be2dac0ae812b0a562bfc08e80f3169e0d7c5b081ad1666037c0b7815c835b1bc491e88b90ffe00a445e91f7164631745ac412b81be03cc5a78aff0d2a1c3408e803d035205ac3f883ed025604ec5b0829b0eca297428a8b33117a11ac5ac87fd16d60cac85041678aae2d8208ec0df01e62d3c0ae835f007a06a457f833716da1a540b3816b0fe204ec5b0829b0eca2ccc242811d06622dac2bf88c11172207c3ff949d23ee11ac16e82391842188a08ec11d15fd059e06f8aff066e2db40ae816706660cb45b58b2300522ccc0b7c3750149059e2ab80df01e62d3c57f833716da1a541918b6102ce2c8c19a835116660acc38b800116b2139c3fe416781be0cdc5b68b610de229740ae81610a5603cc5a78aff0d2a0c8c1af81a906622dac2bf88bf11721fbc3ff8167056247dc17b8b33038e0dd454f416782ba0d7c06f833716da03cc5a78b610de214ac1988b6b0afe230440f81a902c224941618375166622f4a4e8b5908d61c84218925c823b2c8c8ea852681e70cdc06f813d16c20b2c191815d06be001c01e81a915fe059c5918331065a2974161837516660474295816b01e6064452e8b830aee2da495581fb075e12aa0b3c0df02ba0b2c57f8b6d027a2d841af816f02ce2cca0b7c323007a037c014871726ea2dac5ac8805021e1ff4623881f08d60744a02949c82cf04ec7dc415f807a15f20aec0df15fe0cdc06f8bb5169e00f40d492970fd6002c5cf411d96da1be45b5835713c248f430488bf118222b440f86d927a252743518b5908d648c207bc33716d903d6a898b0081df14049cc92710e8903564c281e5133100f613880f701aa00f407780f5035209d413d815d02ce118a081c58907e103de13880d504ea035413880ef01ea06a407b8b4306b503de0af816f050203dc0d4804f0206047419c851a820703dc06a827102060ce49564103807a03dc06f81a90d86043408786e9020505be1408caa82cf0d6c361810d0359057e06a85cd04e103561408271007a03bc07b80f501be06a40ef85ab0b5a049406a815f021a1cd408786e9009e040e081813984aa002206ac27101ea00f40ef85af0b5a489c14080ef01ee059c0b7815d0272035413b824311a64d742a6841682df00f40b3804f05022384092927504e203d407780f701be06a40b7826f179e094c3748a6d0011094e003825516260fc20b3c0f5007a077c2d5800701de091c39a87bb00aa094a0afc16702be09dc2c4851a850309c41ba827704e204ec07781a9000e091c11b85b884e300f41614189a6ee46ea01ec125007901fe0c4831e807b120c07b833701de03d406f81a9000e091c033811b10e21d7c3aa86c300fe237c01e83cb1a9a058c04a827100a64a8c8914271848e233c08d827102ce315c20b403d8236036c01e861508d60a0429d8008850351d464c8c8f0a0a1ed49d9886f108a2dcc72e8539098d00f60b1944300121204a3a8c99191e1ed40d3817d007a1a5429c912322b20f642644279a73e0de400440b785e602da139c6b50dd5099e02e8382839302540e44265899a0fda107c025041d00ae01586b284c7005c28f402183060082130c183145d09461798d148417082c1b4424f9296266a0e0c1c10ddd08b616a82ed1ce508ae242800105a607720f7d35d07e1075e250845104c9070e0038bae837f41bc3669070836f0dfc19b837c833b0bb41758e88831b113c5b44189a4ea1af46b14155959e2b241938ae2829f307c2de8bb8828f191498a81ea8267001c62040f984ea0b0a075c2f3186d03260a18385001502ee0038b3a8163001c16180b106662cea058c007165e02ec058806a8177001c0528095131e069c550845305860cb44748a908163001c161832d012a023c0528323066e0c1c1c9850b0b1e21bc4568a911542180c27c40a5812a2a7a051cbe701f2215c07882b4811f1db455040778ad20eca035c095154901963b390090e49018e346844880a70c94558400b80160494029400b800e01ac00584eb001608340298b3f012a1184205841102e212fc13d851d040e27b440e80a5184e09f4290865b007228ea005c053167e002c035849d0086060c031807708d202042088065097e09ec0eb867f0442023c5db8ef30c6101de1068b891eae434c86789571a1200e404a82ad0b46397a031c43f154d014e374806b00a6018c03b81830dde063203bc06300ce489a031c06b00a6134439b800b162e) (ReplayFast.packedGroup 6 0x24c12c872905ae019c974824700da233c04a81a9007a2634647931516e605a414c835f06ea326430885050a72155c15142d784b208fc036810d07961d6c3344259847e024c03392e9048e01b401e82990cd218449e5855708220962151d2e9191e51d45b98c99034e39743b2936a84b306a401e92e9048e07c4a1b936d07420ef42a140938cd206a401e84590126129ca214093807a024c619423f82be08fc0d4803d04b24cb412a425985464ba40d4877906a200f406c8259245e1a6212cc11d01ee010412c42a38e56030211fd2e9123e00f40d492df048e0c240f88129001228042c082a326b62e3402181630ada155c3bc8351047e30ca162cc87286d0a26049804884b30584335421d807e150210cc2d7019107be0208b188027087400941d18de6217209bc6352381040e3bb84570b2503b601e87f0814f091c3604047803e048c374401f8dd2005c00f8333244e3354144401f8dd2007c01e80171432334c1c28333244e001c01283f0803f001c3748333002e33540238469003e4a2c205884f03dd011e3748333000e0fc43748333244e007c94580070c5203b465e8c40804b07ac9338c6703d5007e374801f01960cc416280470666489c003810304b211da00fc017014e1ba4199817309aa08641ea40178dd207441988007048e0c340d48351058a0b1c00b8025003e04dc2d780fb23290c360e886e90666489c198830d0c8e0b1c5d282c2861b1ba40e88333244e11d425f41d19fe219fc20881d08257176409541d19fe20e9c00381d1007a033c26880c3045647f4076840f0b561ff41f941d1800e1ba41998c411fe2489c65e80ed081e074421a43058b7e09d411b8cde85e30eb432442eb8b2a15ba171c37502b1095e25282568537008c24e848b053503b621f80ec85770aec2a28f6685b70b6c7bd42d989ae0f52169c381056e0832155c33b07a90a464908086811f023c5514113803e044c30a42058b12233c0d040cf81d6033c092820483970bc40e5428984f602c2102c6e900922f02075c0cf03ca0c140928205093a13442678d2b01d644ec89986730012396404a82891ef60bac48d42898be60b62102c0eb227604940048c211a561ba417140eb807a03ac36380471a562754091822b040a465438885ab0cd20a2443b8163259a0b4c1484289a29e0aaa102c04709a23e1c078828910ee48c48e380610bf61d644ac820501610a2607884d11f0e2754023830d0cd20a44058828904e903ae5668a6104422b3402a890f0092011c07581ad038209d2182c1e5019e01240928304863f13440e343058dd234ac17bc22514c10b96092822485c7239c7bd42d9a27644d489c8e590e12401a169c1eb07090a4628b8fd709a23e1a12cc52506624752114c49d05210796103847b019d06f601f8910819f19a45ea81bd0106079411180cf02ee2b141188233046a020c13d822126ba23c4114838083cb06f40bb90f71c962b1413e81e5113a3d920f2c0cf04de417c8558259160106f60de8007019e104c13a9411174a243464b41bd837a079485541bd837a001c64b82590446417a12cc2e721f506f60bb899f009e06f20f2c0cf092209bc7e390f921ee392c38a8ffe837b2f5452f4167800e2cba067d0f921ee19a40b74049800e177c69f80cf00121ba46108049037a13ac371804f03ca059c33489c504b21d646c7848084b302b427580070876139424041e58dc6033c0f28472819f07942ef8d3f009219a400386e3019e096414681b903e1033e02485df1a7e19a400386e9184213ac371804f05a607940de89c50c9e02b416c85170dc2033c44f8bc485b31ba4026843a83cb3fec13785df1a7e0794003800b0cd201243718c2115ce0b5615b838f0ac90b4e0b38d2b175d0b2e0e7806906b10aee2d38e79097a3db215ac5e50b6a4a7a157c381056e04d20e7c381039d0ab65698b7516690a662b481fa84b31ba4695924a836b00bc3618bce8313096462840eb8dd234ac0758b028293049401f81210236001c06c807100aa00f42a381b50dd20b0c1bb8149031204e20a4c55d00e2015458c837702920a64027830c836b001c06c803d15ce151a0a4c0d90cd6247c0a441b3836606d487d84bd1d9d0a6e2a585a70ca90a461de821885033cdc16a8f9284e31bfc20142679e8a09ac714425f93d20a744bc4253806a20ea121cafd10162d9211cd20309a508b6361827483ef07dc9ae422b807a18fa0e7c2b7001506d62d381b2819b00f40d4806700da06d201dc6ad0be213a2002d1fd0c8203f4066826c800300043d6800501b60e9c011849d0062122a000c7c7040e073c01d87ad000a12ec2628d6501b60e9c24e800100463e4c111821f092d07ee01e83ec83cb00f41c441dfa4a24d74147828d08d21d2c66241dda5b20fc20e3c03f035b00f44b2416f8cb6025455040d1834203441824167887e1104221892a828b00fc08d85408097001c8b0814522b60f941f383df222a450489581e900ae120c0b386530c06012c1108125023e0cb4581924b060232fc0b9826c809745840b3860322b60f7c89583e722820f9488a840b226207a424180570086091c0a28f9f1ce2012c3de91af044a4cdc7b5810f083610b40b78121057601ec808416f9f3e12142588b0282cf39c48b0915b07be44ac1f3914107ca4454205913100f207a40a28f9f0096)) (q (ReplayFast.packedGroup 6 0x4db42338009131a040461084790595010602380670042011400281f100821b8c65f828d0526076c97380e90462073c1574051a496325c58b805d001226fc28587d729b1011e0108045000a07c4371804f0082001c0ec815d071210dc1b18a7325ce0772022c6e3000a010400382231a7e2cfc093804703de03642d7866b066a353402240218042012637480478dc600140208007044634fc59f8127023e05440f785af0cd6311c022c60f0dda1cba010c0410dc6001c0108b91044634fc1268127023e03642d78bcf0cd6034c1f8802f866a4f2c1904021800a07c402086e3000e091c0238045004200bc0c381b1052653641cc924b07e209bc0ea850b001205345cc80a7013210140bb4045808e1b8c04993cb237601144ae931502020e12023c00503e20c2402086e3000e091c14480490bbe30849138ffb081610447dc826f0132021c146814d07220134506931504c61864165944b010100be0ed87590042061c371826f005e334427a402f8dc600140f8828d0eb246ec00380a28043001418480410dc6001c12381290cd61ec401081db04820132010c0050252001c02086e3061207c42f789250212234c051400580821b8c003802101860014038903700a209bc64f400581860084092800702361b8c1238005009217cc20880470816177c61084cf01ca077c026802f014705344df8008805f13dc525400580ce00840928121000e010412380d7000a106420982650e7a00bc063843302260f32002c0210dc6035c09286e919a2001c08d8b9900ce030c090803d0082091c00280a3016a105c132826d0d7e176c20d8181012a064c374814d24960e04004854f18a24fec13c40d782ee039424180d681cb019c0618021024a001c08d80410dc6091ca71831900fe0afc3a48347035a244453b80b510920a4206bc021012a049461980410dc6035c072826f131903960dc81d51319035e0928c33029a030e0108125279650dc37191bb0cd210fc96f835f007a001c08d8041048e0114039895d067e13d498a8381070a04040c0826f03aa102c61085290372116423380f70011011600381ef244e063a010c0d7008a05240ea87370186001c12380450dc6010401e812501ae29cc0a480670036048408d82770d861c8c52481c103aa1ba40108b99000a027465c814c804329cc374817718661cdc00d8021237616442aa814c81af011409080410dc6001c0ed8ffb19d61cdc539801b0b562074469866502ee22dc2aa4045824a00f4003804505861ba47fd8143162e04d40398b3a808b011406b922704ee019c0e040d7824a011437486e3009e03c409080070236010412380d702ba2c5c0338101036a492a06bc6e3009e049401e8007008210dc0ea810105a901160228c21024a048401e80070236010437191fd0dd201c408081d505aa2c5c4968135160600141674045808a06b204fc16f000101ee974857680eb159c3254037a4fa4bfa000c00120aa049401b90ea800301d400090ea80eb002c01f80fd064601d410f8fbf040e002c8578079023604d40be8b9921c601ec0ab902480eb081c00590af00f2060c7ae8e4321d2039417e8225026a3fe402a811b1ed610b410e4037841a002c85780370f2e3d7201bc00120aa002c0208d3f044616bc03a820d013e435c8578bff204a035c27782a48003083400590af239e205c1768bff204a00dc8718e4302a6000201bc19b006e01e20cdc20d001642bc8e788170f8e07247ae4079801624b48674037806e01e41064037801642bc7218037047e0104121902500f6081c0cd42438646437458b84b917c61d5a03cd0e9012a002c85791cf102247a44098851102e1e7c40691af17fe409404f90d7098a390c01b843f06461034863861300f2357c6508dcb07f61c3c28783872896437458b84db0a19027e121809f20a9090e02082230335027e005809f215d08fe2e890e88337002c07ec0070e0901ee0cd831f0196011401e80fd093a24b403d90ce83373d7404a81c7093a134408890ae80f742bc03d813482bb2c5c0ae407b807e015c20689110236431c09086c31c863fe403d8d8121d101ee03d880c82fb00fc02b812121ba049482a811b1c8612cc8758b170bae0ae44068813112e1d5c81289110e7a1b0c863807b1ff1055e1818007024a00fc03a805700e6048401e8a2d0236001405187f280f746bc8d68095113601ec13f841b1ed63efa080c66908b24f2c506843f00e601b4033816925be4ba4123936d1866055c37181d523760abc5b98c8f12620e3c23383f502fa14f41b8810101ee04d4206814100d1055e0398c3327964db43348459087e01b4033816925be4ba4123822504f609d41538059028a066c0f582af08ea00bc233820f05a205f20a2c247028903de5b98c8f0ed60fd40be824327920bb4256407380e6342c1e540738cd2116418b823f23e616dc2da94431ed61ca4036806702d24ba41239315141a0894675815704b20adc498807303c20d6406580f684b3002c5a09054847f11648f985b70b6a510c08783171ed60b14394806d00ce02540b492e9131a4c541128a0d02ae09dc07b81210382001207bcf6b0e524c548f99443058a03dc0f8863081ef28342fb810f00da019c0b4888f09e605cc1ac80f71a39055e123838104de24c41ae85e30592035c0ab416984b20b14049d2df047e) (q (ReplayFast.packedGroup 6 0x24407684ab0daa1c0c1d985af1215024626c87030121023e01e833500224a640d4856b01da023c26c870301221d6418a8940812308e426a408f81da00f42b581a9066a004406f806b2532379c00281990daa058c1148af9029e1952035c1b7002300f40d4813b02da0dd4005c05300220b0c014832d024a019c036811f09fa0b0c11186692796076c98a81430192002c22c944309e605cc0508d2880a7004416180290cd2076c98a8333073a081c04a8385036e00f40d4813b00a6088c0b5814b0ad210442068a3d15320aec2e98e6705de44b2029c2c3002200a40ed9315070a06dc09d8333012a3ee402940298586004405880df066602ec04a8aa10c0600a40a18385000100a6008820101610046374809301aa02545508011066e086c01480a50176142c0354029802202ec04a80d505860e7c0a880290a1207cc4c6800880d7029404a808f017601ac938857880d70b0c04a80290c0607cc4c680908023059c04a8aa1002202ec03580df06da180c000406b802201ac05d868d0586029428580cd00d602544f6836d0436027c0ba401181aa0b0c04a89fd015200a455a81f5021e00441c240a9814a01ac07a809515420d7c05480bb0ee2161c43788ad0d1a180c077873f190503d629582c3012a14f40fd89ec81df49f41d440d58732024e16181db0cfe01cc0499315070a050c00540c18c06140c95840b78932072434680fc816b002405b82808157270c1748e82810f2e3c648825a80eb347c43d915d0da24542032c2e919fe0bb473c4029800a0892012c005097e005e06080130586005c012833706ea01d414e81f101ae011c01480871bce005c03a8181002e01d4161802500260a7402386a9066e07c41ba80d706561bcc346835f01be140c032807b8a5603b40ef4075858600941ba833709be005c1af801324d608743da80c308fe069c0f88ad306561a34464802915b22b3c6f381d901de04f4a5f402589be005c1af8013058601ec14e802506ee27dc23f8ad3025e03e4908807515b1009600b807b053a27dc00b807b053a004c0128ae2812f1a3445988c1012e48f2012c017065601ec14e84df03e21a343b38025294e087441b80ab15ae07642228609076e22c407b4025802e137c0f8832b0a0600940ec407b81860b0c05a807b06ee011203dc0170026137c05a804706560d7c03d80450eea035c04380d505660bfc3fb880126ea054c0ff804e80f7004c26f8017008e01ec1af838101ae04bc07a8355242203e6100821c81eb035c6f3839f030208740bc864b0aa2010205ac013008e01ec07a87670d1a005c195838d09be060435480f7116622a442688330a06529c10e88370efa02d431e8553084210fc37885930a92010207bc503273103d600b807b09be0cac012c0250157302c336407b849e034a00bc4df01ca005c4f4833714c6004c530868d002629841af833714c60b0c1ba8a530de6037c10e88dd06aa069c4f08a5105ae379c1918a59027a32140774017802e137c03d8187043a004c530850b01ea02ac52c40f5865e04e2055c01314c21dbc51f82f90cd2116452a407ba5be137a00bc4df0296004c5308323066a005c531868d0ece01ec1aa80e10a7e017c01f8123038e06e447f883714b208740c380ee80f7005c53184df11ea004c5308323004b52ec10e40178026137c19a8a6106be0b0c1bb8a53025e4b4403d921106aa379c52c81790c96154452d401386de137c1b780170026001416180f9046a00f401280ab01ea0cdc0f78069040605840b28daf004a05940b082c3026603e41198031053603dc1ea4203973e087c16c40f580260b0c50c829680d304cc07a836514a60aa406b4013802e0b0c1468a191fe2004c3b986e5040608d413780aa80273fc450c828d0dd20b0c0f5838104de4b641478191002601a2146c2c30513001413d421f8266087c5cd402589b20aaa00bd22706de0b0c00f80170352009213fc6f505161a72132c05105522d6a0c6c18d0145098e02584851f26185c3a8418f831e2da212fc24d0392126407e802902690516a91942c800f001c0a242598b160bc2102c58b0409093e003825e849b001c156424b8b160e420ebc00703ad03462c580d081ab001c06a4247800e4e52055c58b015502b62c580ac8167001c0594243800e4eba120c007063508fe2c583c8843f001c23b421d800e15da10dc007060d08362c5821a83e3001c39d41ef800e33ea0f3c58b0581077e00386fa83bb001c5e64059800e01620ecc007049d07260038b268383001c65741b9800e092a0dac00716f5066e0038a32831f001c5c140c78b16031a0c3c0070f55060e2c589008303001c2bd417d8b160fa2008c58b002105be2c5872282bb001c0f341578b163bca0a9c00715d105460038b3c829b001c58f4135800e1fca089c00729dd042600394d881fb001c92540fb8b16215a07bc58b01f503c62c587c881d3001c4d040e5800e261206cc007131d035e00389aa81a7001c4ba40c3800e266205ac007135d029e00389d28147001c4dc4099800e2732043c007134901c6003897880bb001c4ce4051800e26ca024c007136d011e00389ba808b001c4de4041800e26d2010cedd0ec20f5c1f28ede800b0124002400b801604d2002c0470042011400283090dc6001c04a804100a2024c96f8a73141a19a49e580732376) (ReplayFast.packedGroup 6 0x246203ec007122d01e60038b5a80b7001c5b8402d800e08ea015c2e9033a3e7a003c007012200ac0028147004900ae00382c2802332e40124007800e00140084007800e00ac39587cf005900ae00387cf005600140b481eb0015004600580070f9e00440f5402b800e1f3c008808f0cd20044064877508220862003c00b00ce016c0028275262a19a4015816908b206d4003827b08ea01ce08e800e805701cc02d800504f609d498a86690022047c09381250d8611d40e7824b06961d34121842d152600aa039c05b000a09d413d867f262a19a40808011023e049c361838104960d2c3a684590485016e002827504f6190c02d8b1312b9016e08f8067024e18740da834b034100e607989f6806b17fc35393008063071413d800a805b04040054017801a001404e8f4120ca419c6198031044a17b47b5905d0836184c10b80950bc2273a006c005002e009c0068039005a016c004840f07ce0f6c281850b0a123d34837803500e611447c382cd014e02641ff83c304b100b602d820700120a540438c5104d600b202dc66900b607a40048043041201e408784f50eb20534166407980f21b1c0b1407983d20b34056939708761b6c20783fd02be15cc14f8c7303ad016e0f48009091206fc14a808718a21074135847d278e016a01cc009004e005c01c807900fa010c041808d0c860532046c959286e4b7c12340838106103c7c382cc810707a49cb802480f3005c01c800900f201f61f3907a80f3005c32f8079081e00d6103800907ce0f4c718909d006a11b4852407980f2002201cc009007201e61f38f4c807300e403ac20708f500e604a800907ce38c4016c5d504a500360f28075019e34ac8438f45074600e4839826719261ef48d786130b92002403c83df20d607a4241908b132a00b49f388b5017a00348409085099647b42734079897a422a03ad08b210e17247a281e500121b3420790850e3212d403a80eb209e09a40e540759e8a0e8c4ca819e80b7184c852865904d60c2c2ba820703d241c2013c017004e089437480090822102c02d8a61052a021c0c4807480b7009c027404d85ea0e8a00bd0a3002e42241f38008802f009c374827904160bda007c0e9002e27ec015804d011a2a1c007808f0931003e0158201001d013603c8201009a00ac58080e9002e27ec0d18b050ed20aa452180790c6e026c20d805b19aa1dec18983330a922bbc033923515fa1b4c3788131022e0e2c57d405b960a016c57c8b031cba1424733407b8666286a02dc05b0ab601e202dc05b00f300ac007405b80b60e7c582405b802e27ec03c853715fa021402d407980f2016e02d80e9009a026c0158b0115f63664417881b0896030203cc04d00562c04074801713f6021457e813127a64a9c08783b50e9213cc644846b03fa20b202dccd51605013657b804d005606ec007404d95ee00ac007801700562c04581860302ce1264954805b08ae0e0415b8078802f037c00b402ba5be2bfc0268b05033619a422c8af7002e27ec03e8d86802f0244007caff0266059c24c800f0a1624bc2828b030d6e2be4199802b245e01b4108400f8932059c57f807b033607742c7801710d62bdc42992a9010627ec19b81330932059c9ae81f5255202bc0fb8183074a0f441208299001e535a041cb0103ba2bfc03b8b03091a0ed49cb835304820fbc57e853106e5005e20d8083002e2c02041c04d010627ec048c02102d1013698a80770c8a0132041c14b010501f657f819b02960254543886b105601ec0ee808f00f9020e04a8a870106023e00281ea81072bfc03d819b03ba163c435882b00fb2b2417c89ad15f60ed49e5936c80f71dbc581807780b21ba2035c01306661172031c36b03a100be0cb802e80b7158408140538026070a026c04d004900ce01982e0805f016c136402984ea09fc1824021805e0cb402c83370022037c01e8029000a008424c810901fa097c285837501fd00860088059005e0cb40298029023e1d740c881fb00ee16ac00280df04ea00f40d4833700da019c3bf814b057a02bc10280bf00c609fc30a81951526132c0104063800a06a403b82750b5616bc145827f0d8a0d3426084cb0925014e008802f00520cb402c833701be06a401e811f000a1d74033806d00a605dc5c082cd288618540b981b3197a12640ab8af880a708ec0578c7504bd00be02c8337005e013c3818083087e014a02cc3330025014e19a802f00220c8c06f802909be04cc0e181ef031e013c304850b0d1a0c4436e81e3116601a443993530fce01ea017c0110646037c52f801314c206bc19b813314ba0574285806301ca31ac45940178476507a008c36f002201ac0b0803d01be047c002874d012a014c19b837504ea005c02c85692796013c58a807d00620cd4017823914da19dc92e82a7047a0444886407d802201ac0b0874d000a037c029827500fa005c58a836f066e15a42ab8375007a0c8c0a5832d049602fc01088eb091e08f43a74021812a001458180c504c62c143458af8802f004403581610e9a0014029827500fa047c01e814b015e005c9568207065a01b4334824b0b5a0c143ad80bf00ee064c549802101c60a9a035c28900150046008803d02e1004601e83ed007a06a4035816b0022023c3bc872b000a09d4a6e8666811f01ac008803d066a0014047874904ea)))) (q (q (ReplayFast.packedGroup 6 0x538456e827101f600540168eea802b106c4a183fd1dc5004e04d8adf0186069c03b8ae30a1615e443788ad0c06003c229877115b62eec17693d080232b7c00a870d004a025400880cd13ee004c56c80190136030c229800f06e21a5400f83c5189a050420690d28033005456f8019004a0ccc01a870d012a004435c8115041e03a2009cadf002a006401a802500260d9c1e0401395be005400c8acf00260094199870d012a004401a923500360ac406689f70136030c2298d8710da1bf443787f9109614f40d38913001e0dc406e81730ffa2b6c08386b1061e13fc0838e3f0d5e00ec044808b00dd006e9118359030a03c200acadf002a02fc04d8ae500d62b8c007801b0e3a2b3a00dc01515ca2b7c05f806b15c600d4007801b15b200942b3931906ce363a00dc09b018600942838ccd10da1bf41dc80cd13ed00565728035004a006c00a8ace80372b7c007806b15c6026c06186ab064e180c62140158e020054196810d00361cc418e811504c206f40e980f280232b9405f801d0022017403e8083010e113c2ac4011817e00f400889f6807b02fc069844d01dd007605f8025003a017414c800f15b211340d5401d8136007456c8539242a21b445180bf0de6003ca8a86e6803b0a640124015802a007411b8284806f2b9400cc0c300322b8a01ac0951505006604d803510de22b43018018806b142c66640198a1600643b5870d016e1b5c36e86ab0d520c8c051809f023200f200cc0192a02021a00cc00f06e214f40d3870d0b06027405b809b003e114c90a9213006e21bc43588730cae196c39f8741115a006404b8467014e4ce40aa401f813603d456e4013840e0092008c45301dd001e055800880070d2403f93708003004c0018001015a001c001801108a602c2008c007034e003c0008053065602a438980c1188624543518248800f011c00180490a16025406c80a90002003c19580070082004403894a718be009402280d72a620eea008c047001e0cac024850b00420022003c0010656024c0038021066e0314022400780020cac04980030092113405980710e26517446580510d464bac05240038026000c003804705520002001c00300220e9c0cc801f006a02142ad84eb015e0ad420b40358022000c00280a9000e000404a80350a120aa4113401f800a02a404a801f1fae00d67c78efd1e62456200fc3a70ab61362001c001007e000a008c001000a06c4008877b003e0c4c01a8125246a179c10940358daa0c4c0d8801f0ef600d47f8867a806b003c002854a8023000403a80a90002004402781251dae00147b486d500aa003c16e87cb2059004605480051ed2000410a8016800f001c046854919aa02a404780df0122166404c820100b6004405e808500f2140c1db94432241004629f850922a1001e00880a9011e080402d80df012214dc00380bd0a1e156c275915108ae140c0cc8079015e07a48f985b5261500460038d2d0179001e009820100b6023c054868b0a124562000c0530d8e039405d80a908a2001c531820114ba142c15087e7147e21bc4358095115a1ffc51c801114b20cdc4f480350a66112439f832304aa13b415880eb00020d0c1bb8a52806b02ec072800714c60cdc1508a3f012a28e401a80eb86be05641b14035800e298c1008a5d01ca014c36380a901d6310c39f80bb08a2142c3f38bdf001e0cdc4f480350d0e1a4404a8a3910d61ffc47988f700020ddc529812f0f060d12075c00f00a61a4c52b80bb01ca1b1c0038a630402297419b89e900222964228850b0fce21b437e825505ce0bb499c833d14b5004605d80530d8e02a40038a63040229740728451034e1c4c00281490192003a003c00700a6039405d80110a12140c52b8a5901be02bc424808509d627a41da874914b6115c9188a5508d608ba008c00701d6039405d845100a61b1c054913708ae2f1c008912081d702ec00380e508a2014c36380a9226e115c52a80af076a3224417881b07d502be08784f527a621dc35d85490ab60a0a003ca5d0176014c36380a90a1603940d3870d08a202bc43788ad0eda001c082874301ee1b5a003ca5d0176014c36380a90a1603941508a3f012a28e40d3870d08a202bc43688a310d61db432b80eb13d20b8c52986f308721a8c3548a59000e0d7c46e800f14ae48f429792eb14b5001e003800081d7297405d80530d8e142c07282a1147e025451c81a70e1a1144057886d11461bf443588f701d6294c118812d005a507a075c53d0c4a03ac17580ed034903de346800e81930ba4064404d98ca0944634402b80563d3c02690a681eb114c9e440f3943e003a077ce09001d03b635386a5238103ae3ff877102b61bcc6c5872708720dac0858689246619d409b40e984ee09ec0ea81d303c1038e0048017074e015c60e40d5a4ce46ea067c053013a07cc1a040c99d0e0bb47ce40c58c0a12a2034c5fd1dad00f60d4803d0251001e00380688183001c13240b7800e02da00fc007003d02fe003824c817b001c5a840bb800e297a058c007031902be00382fa815b001c0c740a9800e2ff2053c0070381029600383d480a7001c02940a3800e04d2050c00703d9027e0038112813b001c07e409b800e2b8204cc0071689024e00380a28123001c508408f800e2dba046c00716c50176003805c810f001c4fc4083800e) (ReplayFast.packedGroup 5 0x30c2014c01316cd009600982a68047004c3cc4011997e0042010c27d0141007e0098f4c80370a1c008401980263e3a00acf67002700c40e280150026000c1d3800f024a0bcc00b4003823604940014013801e0714095801919660c0432d801b090a0b7c6f7800f012a004c07380b90f821a3457a401b85ea125200cc0150032003c00981c500b2002c5d292030036121400e80bb14c23bb4349808114ad00765d29203024e0cb4010838100520b1c39685af09aa0eca00dc0150032006c0958095001e004c17a941d0f8a1f048f4801d22b239bc5a4803322ba1044207814512de44ba00ec65b0c5a1c340108380803704ac04a800f00260714481804b01ce0bd43e18eff1e123bdc44b84a30ce6144c386802105a5006600a800f074e0ba400b4015801e071400a812511d600540058125012a004c0e28ba52406135c01180bd0222003c034865b1db20bd40254015838a005400c811b0242002c116800f05e6038c0b78095001e004c0e282f3072a013200cc015038a01ca00ac1c5002a046c001c121000608b40054003819600fc0d6812101f6118c02a8002802b02540078013038a1bdc174802b0746005c00582f5283a1f1440a8ba51c6a480c34f8d808027081c00040118022006456c855b002a080457280c30b06335401c8ae30346003c00988c315b9006624e801500220804572809b0b06006c00e8ae325de006456d87a3116622ac40f8847114600e429f8d6900c6131c56e80bf08d64dea00cc0110b0600640a580388033026c00e8ae30c060044100849d25de006c00c80c308a2005457289f70a7e043c00f8323108644ec0bf846b08ae185200fc10f002206c404d86030186114424e801504022b943b4802500ce01b400f88b30dae1a8c355936d24622b3c1e5817b02fa034200fc809108e0fac26383b508d613c200ec01b00221dec04d80c3004a0c4c19981bb00ce2b3c1398ad7079e2c6c08b8ada80370044012850909f62b8c03d8ada80330054008820115ca009402f801909f62b6c19987d6803300441008ae5001e1a5400a805f01361da4061890913ee068c29f83710a6a3bec2a48adc802b005456c80110b0600e4070800e802b036c00880151a5a2b8a00ac0110b0600e41008ae500262b7429b809b0c060094424855b0e9245442818adb0fae48c4196800502e63c0c00740138136004406180250cf202143a38adb0a06166467b8ad7041a2c6c1968ace80232b7c03b8ae300220d7c01a803706f627dc0078377017e4a0456c80c301361dc4097856708a6069c04a80250c06142c2bc871d10de21ac56788ad0ffe0cb406a81f904ba2b6c5dd801302f2)) (q (ReplayFast.packedGroup 3 0x31c0e685cb0035003600282e5000f0014007827b0026001c008801d1a09001e00983a7001a003c008899501920f9c0034013802a00460088043001e09d413d8019048a00c408f8127003a1b0c54983011966008c205865b005a203c44591af2396106c18b944323e608fc1d94011802e015c00c8221001e09d413d801311d6234426b802f0042004200cc00f04ea09ec00c8027005601cc06488d10cb600d404080bc8033003c004800701920f940324015806e00a400c83e30029005e00280248013007c00483e5002d00a61f080288027004c15d403780260b6a01ac01304ad00ce009818a8063004c303402d8026) (q (ReplayFast.packedGroup 1 0x44003803f002e049408d80550012003c090822b000608b40f384f100ee00cc05a80cf027d0046002800d000e018401f812502360484116891102de) (ReplayFast.packedGroup 0 0xb0002001413d8005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33238 : (runProg 6 (evenMask 217) (s33238,get4 s33238 0) p33238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7451 u118 118),(R u1 Z3 1)⟩,⟨Z966,(R Z5114 u90 90),Z966,Z966⟩,⟨(R u102 Z1901 102),(R Z6080 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u36 Z2661 36),(R Z6904 u70 70),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7667,(R u65 Z237 65)⟩,⟨(R u24 Z1135 24),Z5312,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2110,Z6234,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z7047,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4272 u32 32) u96 96),(R Z7756 u116 116),(R u15 Z524 15)⟩,⟨Z1341,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2248,(R Z6476 u108 108),Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R (R Z7166 u108 108) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4766,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5825,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7276 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7581,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z5179,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,Z6106,Z1990,Z1990⟩,⟨(R u113 Z2745 113),(R Z6971 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R Z7684 u122 122),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R (R Z5370 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2138,(R Z6282 u116 116),Z2138,Z2138⟩,⟨Z2991,(R Z7102 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4406 u90 90),(R (R Z7788 u108 108) u116 116),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1393,(R (R Z5603 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2342,Z6536,Z2342,Z2342⟩,⟨Z3198,(R Z7186 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5846,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6648 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,Z7296,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3704,(R (R Z7626 u108 108) u122 122),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1074,(R Z5222 u90 90),Z1074,Z1074⟩,⟨(R u36 Z2035 36),(R Z6159 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2837 127),(R Z6988 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7704 u122 122),(R u1 Z414 1)⟩,⟨Z1277,Z5413,Z1277,Z1277⟩,⟨Z2154,(R Z6332 u108 108),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z7121,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4538 u32 32) u96 96),(R (R Z7832 u118 118) u122 122),(R u79 Z657 79)⟩,⟨Z1469,(R (R Z5727 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2369 u38 38),(R Z6562 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3240 63),Z7228,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4877,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,Z5864,Z1785,Z1785⟩,⟨(R u113 Z2537 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7351 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,Z7646,(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R (R Z5266 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 Z2070 102),Z6203,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u24 Z2878 24),(R (R Z7027 u70 70) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z478,Z4032,(R (R Z7726 u108 108) u122 122),Z478⟩,⟨Z1298,(R (R Z5461 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2203,Z6423,Z2203,Z2203⟩,⟨Z3097,(R Z7144 u122 122),Z3097,Z3097⟩⟩,⟨⟨Z707,Z4678,(R (R (R Z7852 u116 116) u118 118) u122 122),Z707⟩,⟨Z1505,(R (R Z5743 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u102 Z2388 102),(R Z6591 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3261 127),(R Z7247 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4899,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1829 36),(R Z6040 u70 70),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R Z6704 u116 116) u118 118),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨Z3547,(R Z7392 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R Z7471 u116 116),(R u1 Z7 1)⟩,⟨(R u24 Z971 24),(R (R Z5141 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,(R Z6087 u70 70),Z1923,Z1923⟩,⟨(R u36 Z2667 36),(R Z6908 u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z249,Z3800,(R Z7671 u118 118),Z249⟩,⟨Z1168,(R Z5333 u90 90),Z1168,Z1168⟩,⟨Z2116,Z6248,Z2116,Z2116⟩,⟨Z2976,(R Z7051 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4298,(R (R Z7760 u108 108) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1363,(R Z5562 u90 90),Z1363,Z1363⟩,⟨(R u36 Z2256 36),(R Z6492 u122 122),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3166 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4780,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5830,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2476,(R Z6627 u122 122),Z2476,Z2476⟩,⟨Z3321,(R Z7280 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7587 u122 122),(R u65 Z30 65)⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨Z2006,Z6131,Z2006,Z2006⟩,⟨Z2775,(R Z6975 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z341 79),Z3858,Z7688,(R u79 Z341 79)⟩,⟨(R u24 Z1201 24),Z5397,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2142,(R Z6292 u122 122),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7107,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4469 u32 32) u96 96),(R (R Z7795 u116 116) u122 122),(R (R u76 Z614 76) u108 108)⟩,⟨Z1403,(R (R Z5607 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2347,Z6543,Z2347,Z2347⟩,⟨Z3203,(R Z7200 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4837,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1726 36),Z5850,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2524 49),(R Z6655 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7333,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R (R Z7632 u118 118) u122 122),(R u65 Z71 65)⟩,⟨(R u24 Z1078 24),(R Z5229 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2039,(R Z6168 u122 122),Z2039,Z2039⟩,⟨(R u127 Z2847 127),(R Z6992 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,Z7712,(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2162,(R Z6340 u116 116),Z2162,Z2162⟩,⟨Z3080,(R Z7126 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z669,(R (R Z4544 u32 32) u96 96),(R (R Z7836 u108 108) u122 122),Z669⟩,⟨Z1479,(R (R Z5731 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u102 Z2376 102),(R Z6567 u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3249 127),(R Z7233 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z885,Z4882,Z885,Z885⟩,⟨Z1811,Z5868,Z1811,Z1811⟩,⟨(R u49 Z2542 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7357 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3756,(R Z7651 u122 122),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1094,Z5290,Z1094,Z1094⟩,⟨(R Z2081 u100 100),Z6212,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z7031 u70 70) u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z483 u12 12),Z4048,(R (R Z7730 u116 116) u118 118),(R Z483 u12 12)⟩,⟨Z1302,Z5486,Z1302,Z1302⟩,⟨Z2214,(R Z6438 u116 116),Z2214,Z2214⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7154,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z718 u70 70),Z4694,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1509,(R (R Z5747 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u102 Z2392 102),(R Z6600 u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),(R Z7254 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z935,(R (R Z5062 u32 32) u96 96),Z935,Z935⟩,⟨(R u36 (R Z1840 u4 4) 36),(R Z6054 u70 70),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u49 Z2597 49),(R (R Z6711 u118 118) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7422 u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R Z7488 u118 118) u122 122),(R u1 Z18 1)⟩,⟨(R u24 Z977 24),(R (R Z5145 u32 32) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1961 102),(R (R Z6092 u70 70) u116 116),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2705 49),(R (R Z6915 u70 70) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3814,(R Z7676 u118 118),(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5341 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,Z6260,Z2128,Z2128⟩,⟨Z2980,(R Z7065 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4326 u32 32) u96 96),(R (R Z7766 u116 116) u118 118),(R u79 Z550 79)⟩,⟨Z1369,(R Z5571 u90 90),Z1369,Z1369⟩,⟨Z2300,Z6504,Z2300,Z2300⟩,⟨Z3183,Z7177,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z748 79),Z4791,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5835,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2494,(R Z6634 u108 108),Z2494,Z2494⟩,⟨Z3326,(R (R Z7285 u108 108) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7604 u122 122),Z35⟩,⟨Z1051,Z5189,Z1051,Z1051⟩,⟨Z2015,Z6143,Z2015,Z2015⟩,⟨(R Z2779 u38 38),(R (R Z6979 u70 70) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z349,Z3862,(R Z7695 u118 118),Z349⟩,⟨Z1235,Z5402,Z1235,Z1235⟩,⟨Z2146,Z6314,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z7112,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4524 u32 32) u96 96),(R (R Z7817 u118 118) u122 122),(R u15 Z622 15)⟩,⟨(R u76 Z1430 76),(R (R Z5658 u32 32) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2352,Z6548,Z2352,Z2352⟩,⟨(R (R Z3225 u118 118) u122 122),Z7218,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4852 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1757 102),Z5856,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2528 113),(R Z6663 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7339,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7638 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z5236 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u36 Z2049 36),Z6184,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,(R (R Z6999 u70 70) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7716 u118 118),(R u65 Z447 65)⟩,⟨Z1290,Z5440,Z1290,Z1290⟩,⟨Z2180,Z6404,Z2180,Z2180⟩,⟨Z3087,Z7131,Z3087,Z3087⟩⟩,⟨⟨Z688,(R (R Z4550 u32 32) u96 96),(R (R Z7843 u108 108) u116 116),Z688⟩,⟨Z1491,(R (R Z5735 u32 32) u96 96),Z1491,Z1491⟩,⟨Z2380,Z6576,Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7237 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z889,Z4888,Z889,Z889⟩,⟨(R Z1815 u100 100),Z5872,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2546 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3524,(R Z7374 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3761,(R Z7659 u122 122),(R (R u68 Z190 68) u100 100)⟩,⟨(R (R Z1123 u70 70) u88 88),Z5296,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2095,Z6219,Z2095,Z2095⟩,⟨Z2912,(R (R (R Z7036 u70 70) u118 118) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z489 76),Z4190,(R Z7736 u108 108),(R u76 Z489 76)⟩,⟨Z1306,(R Z5520 u90 90),Z1306,Z1306⟩,⟨(R Z2237 u108 108),(R Z6445 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7158 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4714,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1519,(R (R Z5751 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2401,Z6607,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7262 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z941,Z5083,Z941,Z941⟩,⟨Z1885,(R Z6063 u70 70),Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R Z6889 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3569,(R Z7431 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R Z7573 u108 108),(R u65 Z22 65)⟩,⟨Z985,Z5169,Z985,Z985⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R Z6098 u70 70) u122 122),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u49 Z2719 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R (R Z7680 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z5366 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2134,(R Z6274 u108 108),Z2134,Z2134⟩,⟨Z2987,Z7096,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z557 79),Z4359,(R Z7777 u108 108),(R u79 Z557 79)⟩,⟨Z1388,(R (R Z5587 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2326,Z6519,Z2326,Z2326⟩,⟨Z3194,Z7181,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4802 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5840,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,Z6640,Z2504,Z2504⟩,⟨Z3375,(R Z7289 u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,(R Z7617 u122 122),(R u1 Z43 1)⟩,⟨Z1063,(R (R Z5197 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2027,(R Z6151 u108 108),Z2027,Z2027⟩,⟨(R u63 Z2815 63),(R Z6983 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u68 Z386 68),Z3873,(R Z7700 u108 108),(R u68 Z386 68)⟩,⟨Z1259,Z5409,Z1259,Z1259⟩,⟨Z2150,Z6322,Z2150,Z2150⟩,⟨(R u127 Z3051 127),(R Z7116 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4529 u32 32) u96 96),(R (R Z7825 u108 108) u118 118),(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5662 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2360,Z6556,Z2360,Z2360⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7224 u116 116),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4856 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1771 36),Z5860,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2532 113),(R Z6672 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7346,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7642 u122 122),(R u65 Z126 65)⟩,⟨Z1086,(R (R Z5262 u32 32) u96 96),Z1086,Z1086⟩,⟨(R u102 Z2059 102),Z6195,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2871,(R (R Z7017 u70 70) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z455,(R Z3996 u90 90),(R Z7722 u122 122),Z455⟩,⟨Z1294,(R (R Z5457 u32 32) u96 96),Z1294,Z1294⟩,⟨(R (R Z2188 u108 108) u122 122),Z6416,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3093,(R Z7135 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z694,Z4636,(R (R (R Z7847 u108 108) u116 116) u122 122),Z694⟩,⟨Z1496,(R (R Z5739 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2384,(R Z6584 u108 108),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7243 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z911 u90 90),Z4895,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u36 Z1821 36),(R Z6032 u70 70),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2550 49),(R Z6696 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R Z7381 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,Z7663,(R u1 Z201 1)⟩,⟨(R (R Z1127 u70 70) u118 118),Z5301,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2105,(R Z6223 u116 116),Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z7043,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4212 u32 32) u96 96),(R Z7752 u118 118),(R u76 Z500 76)⟩,⟨Z1311,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1311,Z1311⟩,⟨Z2243,Z6458,Z2243,Z2243⟩,⟨(R u63 Z3140 63),(R Z7162 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4757 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,Z5819,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6612 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7271 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z951,Z5099,Z951,Z951⟩,⟨(R Z1894 u38 38),(R Z6071 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z6899 u70 70) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7441 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7458 u116 116),(R u1 Z4 1)⟩,⟨Z967,(R (R Z5116 u32 32) u96 96),Z967,Z967⟩,⟨(R u102 Z1905 102),(R (R Z6082 u70 70) u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u36 Z2664 36),(R Z6905 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3778,(R Z7668 u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1136 24),(R (R Z5316 u32 32) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2112,Z6242,Z2112,Z2112⟩,⟨(R Z2961 u122 122),(R Z7048 u108 108),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4282,(R Z7757 u118 118),(R u15 Z525 15)⟩,⟨Z1343,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨(R u36 Z2250 36),(R Z6482 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3162 127),(R Z7167 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1550 u96 96),Z5826,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2454,(R Z6622 u118 118),Z2454,Z2454⟩,⟨Z3318,(R Z7277 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7583 u108 108),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z5181,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2001,Z6112,Z2001,Z2001⟩,⟨(R Z2750 u118 118),(R Z6972 u70 70),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R (R Z7685 u116 116) u118 118),(R u79 Z334 79)⟩,⟨(R u24 Z1194 24),(R (R Z5371 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2139,(R Z6284 u116 116),Z2139,Z2139⟩,⟨Z3018,(R Z7104 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z603 76),(R Z4419 u90 90),(R (R Z7790 u108 108) u122 122),(R u76 Z603 76)⟩,⟨Z1394,(R (R Z5604 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2343,Z6538,Z2343,Z2343⟩,⟨Z3199,(R Z7187 u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z760 15),(R Z4819 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5847,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6651 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7329 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,(R Z7627 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1075,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1075,Z1075⟩,⟨(R u36 Z2036 36),(R Z6160 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2840 127),(R (R Z6989 u70 70) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R Z7707 u108 108),(R u1 Z415 1)⟩,⟨Z1280,Z5414,Z1280,Z1280⟩,⟨Z2155,Z6335,Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z7123 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4539 u32 32) u96 96),(R Z7833 u108 108),(R u79 Z658 79)⟩,⟨Z1470,(R (R Z5728 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R Z6563 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3241 63),Z7230,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,Z5865,Z1808,Z1808⟩,⟨(R u113 Z2538 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7352 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3746,(R Z7647 u108 108),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u24 Z1091 24),(R (R Z5267 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2071 102),Z6204,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2880,(R (R (R Z7028 u70 70) u108 108) u116 116),Z2880,Z2880⟩⟩,⟨⟨(R Z480 u12 12),Z4034,(R Z7727 u116 116),(R Z480 u12 12)⟩,⟨Z1299,(R (R Z5462 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2204,(R Z6430 u108 108),Z2204,Z2204⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7149 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨Z1506,(R (R Z5744 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u102 Z2389 102),(R Z6592 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3263 127),Z7248,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z917,Z4900,Z917,Z917⟩,⟨(R u36 Z1830 36),(R Z6042 u70 70),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2594,(R (R Z6706 u116 116) u122 122),Z2594,Z2594⟩,⟨Z3550,(R (R Z7395 u116 116) u118 118),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7472 u118 118),(R u1 Z8 1)⟩,⟨Z972,(R (R Z5142 u32 32) u96 96),Z972,Z972⟩,⟨(R u102 Z1951 102),(R Z6088 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2669,(R Z6910 u70 70),Z2669,Z2669⟩⟩,⟨⟨Z258,Z3810,(R Z7672 u122 122),Z258⟩,⟨Z1171,(R Z5336 u90 90),Z1171,Z1171⟩,⟨Z2121,Z6250,Z2121,Z2121⟩,⟨Z2977,(R Z7052 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4300,(R (R Z7761 u108 108) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1364,(R Z5563 u90 90),Z1364,Z1364⟩,⟨(R u36 Z2259 36),Z6494,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3175,(R (R Z7171 u116 116) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z745 79),Z4781,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5831,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2477,(R Z6628 u122 122),Z2477,Z2477⟩,⟨Z3322,(R Z7282 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7590,(R u65 Z31 65)⟩,⟨Z1044,Z5186,Z1044,Z1044⟩,⟨Z2009,Z6132,Z2009,Z2009⟩,⟨(R Z2776 u38 38),(R Z6976 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,Z7690,(R u79 Z343 79)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5399,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2143,Z6310,Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,(R (R Z4470 u32 32) u96 96),(R (R Z7796 u118 118) u122 122),Z618⟩,⟨Z1409,(R (R Z5655 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2348,Z6544,Z2348,Z2348⟩,⟨Z3213,Z7215,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4838 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1737 u38 38),Z5851,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2525 113),(R Z6656 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7334,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7633,Z88⟩,⟨(R u24 Z1079 24),(R Z5231 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2040,Z6170,Z2040,Z2040⟩,⟨(R u127 Z2849 127),(R Z6994 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R Z7713 u108 108),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R Z5428 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2167,(R Z6342 u118 118),Z2167,Z2167⟩,⟨Z3081,(R Z7127 u122 122),Z3081,Z3081⟩⟩,⟨⟨Z671,(R (R Z4546 u32 32) u96 96),(R Z7839 u122 122),Z671⟩,⟨Z1481,(R (R Z5732 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2377,(R Z6568 u122 122),Z2377,Z2377⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z886,Z4884,Z886,Z886⟩,⟨(R Z1812 u100 100),Z5869,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7359 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3758,Z7653,(R u68 Z179 68)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨Z2083,(R Z6214 u108 108),Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7032 u70 70) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z484,(R Z4134 u90 90),(R (R Z7731 u116 116) u122 122),Z484⟩,⟨Z1303,Z5490,Z1303,Z1303⟩,⟨Z2229,(R Z6440 u116 116),Z2229,Z2229⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7155 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z719 u70 70),Z4696,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1510,(R (R Z5748 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2393,Z6602,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z7255 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z936,(R Z5074 u90 90),Z936,Z936⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z6056 u70 70),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u49 Z2598 49),(R (R Z6712 u118 118) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3563,Z7423,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7567,(R u65 Z19 65)⟩,⟨Z979,(R (R Z5146 u32 32) u96 96),Z979,Z979⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R Z6094 u70 70) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u49 Z2706 49),(R (R Z6916 u70 70) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3816,(R Z7677 u122 122),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5352 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,Z6264,Z2130,Z2130⟩,⟨Z2981,(R Z7067 u122 122),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4327 u32 32) u96 96),(R (R Z7767 u116 116) u122 122),(R u79 Z551 79)⟩,⟨Z1370,(R Z5573 u90 90),Z1370,Z1370⟩,⟨Z2312,Z6507,Z2312,Z2312⟩,⟨Z3186,Z7178,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z749 79),Z4793,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2501 u108 108),(R Z6635 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3327,(R (R Z7286 u108 108) u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7611 u122 122),(R u1 Z40 1)⟩,⟨Z1052,Z5191,Z1052,Z1052⟩,⟨Z2016,Z6144,Z2016,Z2016⟩,⟨Z2806,(R (R Z6980 u70 70) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3863,(R Z7696 u122 122),Z353⟩,⟨Z1236,Z5404,Z1236,Z1236⟩,⟨Z2147,Z6316,Z2147,Z2147⟩,⟨(R u127 Z3045 127),(R Z7113 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4525 u32 32) u96 96),(R Z7818 u108 108),(R u15 Z630 15)⟩,⟨(R u76 Z1440 76),(R (R Z5659 u32 32) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2354,(R Z6551 u108 108),Z2354,Z2354⟩,⟨(R Z3226 u122 122),Z7219,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4853 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1762 u100 100),Z5857,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2529 113),(R Z6664 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R Z7340 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,Z7639,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1083,(R (R Z5247 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2050,Z6186,Z2050,Z2050⟩,⟨Z2859,(R (R Z7004 u70 70) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3930 u32 32) u96 96),(R Z7717 u122 122),(R u65 Z449 65)⟩,⟨Z1291,(R (R Z5443 u32 32) u96 96),Z1291,Z1291⟩,⟨(R (R Z2183 u108 108) u122 122),Z6407,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3089,(R Z7132 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z689,(R (R Z4551 u32 32) u96 96),(R (R Z7844 u108 108) u118 118),Z689⟩,⟨Z1493,(R (R Z5736 u32 32) u96 96),Z1493,Z1493⟩,⟨Z2381,Z6580,Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z7238,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z902,Z4890,Z902,Z902⟩,⟨Z1817,(R Z5934 u108 108),Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6691 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3525,(R Z7378 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z7660,Z194⟩,⟨(R (R Z1124 u88 88) u118 118),Z5297,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2096,Z6220,Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z7040,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z492,(R (R Z4209 u32 32) u96 96),(R Z7738 u116 116),Z492⟩,⟨Z1307,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨(R Z2238 u108 108),(R Z6447 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4721,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1520,(R (R Z5752 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6608,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7263 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z948,Z5084,Z948,Z948⟩,⟨Z1886,(R Z6064 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2632 113),(R Z6890 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3570,(R Z7433 u122 122),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7576 u118 118),(R u65 Z23 65)⟩,⟨(R u24 Z988 24),Z5173,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1977,(R (R Z6099 u70 70) u122 122),Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R Z6935 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R (R Z7681 u108 108) u122 122),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R (R Z5367 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,(R Z6276 u108 108),Z2135,Z2135⟩,⟨Z2988,Z7097,Z2988,Z2988⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7779 u116 116),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1389,(R (R Z5600 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2327,(R Z6522 u116 116),Z2327,Z2327⟩,⟨Z3195,(R Z7183 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),Z4807,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5841,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2505 u108 108),(R Z6643 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3376,(R (R Z7290 u116 116) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R Z7622 u122 122),(R u1 Z44 1)⟩,⟨Z1070,Z5205,Z1070,Z1070⟩,⟨Z2028,(R Z6152 u108 108),Z2028,Z2028⟩,⟨(R u63 Z2824 63),(R Z6984 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u68 Z397 68),Z3874,Z7701,(R u68 Z397 68)⟩,⟨Z1260,Z5410,Z1260,Z1260⟩,⟨Z2151,Z6323,Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R Z7117 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4531 u32 32) u96 96),(R (R Z7826 u108 108) u122 122),(R u79 Z647 79)⟩,⟨Z1464,Z5699,Z1464,Z1464⟩,⟨Z2361,(R Z6558 u116 116),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z7225 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4857 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1772 36),Z5861,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2533 113),(R Z6674 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7348 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,Z7643,(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R (R Z5263 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z2060 102),Z6196,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u24 Z2872 24),(R Z7018 u70 70),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z459,(R (R Z4006 u32 32) u96 96),(R Z7723 u108 108),Z459⟩,⟨Z1295,(R (R Z5458 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3094,(R Z7136 u122 122),Z3094,Z3094⟩⟩,⟨⟨Z695,Z4638,(R (R (R Z7848 u108 108) u118 118) u122 122),Z695⟩,⟨Z1497,(R (R Z5740 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u102 Z2385 102),Z6587,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3258 127),Z7244,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4896,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1823 36),(R Z6034 u70 70),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2551 49),(R Z6700 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z7382 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3769,(R Z7664 u116 116),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5307,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2107,(R Z6227 u118 118),Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z7044,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,Z4262,(R Z7753 u122 122),Z503⟩,⟨Z1312,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1312,Z1312⟩,⟨(R u36 Z2244 36),Z6460,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3151 127),(R Z7163 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4763,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1546,Z5820,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6615,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7273 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z960,(R (R (R Z5104 u32 32) u90 90) u96 96),Z960,Z960⟩,⟨(R Z1896 u38 38),(R Z6072 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z6900 u70 70) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7442 u118 118),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7459 u118 118),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5127 u32 32) u96 96),Z969,Z969⟩,⟨(R u102 Z1906 102),(R (R Z6083 u70 70) u108 108),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2665,(R Z6906 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z7669,(R u65 Z239 65)⟩,⟨Z1155,Z5323,Z1155,Z1155⟩,⟨Z2113,Z6244,Z2113,Z2113⟩,⟨Z2968,Z7049,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z529 15),Z4286,(R Z7758 u122 122),(R u15 Z529 15)⟩,⟨Z1349,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1349,Z1349⟩,⟨(R u36 Z2253 36),(R Z6488 u118 118),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3163 127),(R Z7168 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4773 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5827,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2465,(R Z6623 u118 118),Z2465,Z2465⟩,⟨Z3319,(R Z7278 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7585 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5183,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2002,Z6120,Z2002,Z2002⟩,⟨Z2764,(R Z6973 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R (R Z7686 u116 116) u122 122),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),(R (R Z5372 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2140,(R Z6286 u118 118),Z2140,Z2140⟩,⟨(R u63 Z3019 63),(R Z7105 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R (R Z4426 u32 32) u96 96),(R Z7791 u116 116),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1396,(R (R Z5605 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,⟨Z3200,Z7191,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4827 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5848,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6652 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7331 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7629 u122 122),(R u65 Z69 65)⟩,⟨Z1076,(R Z5227 u90 90),Z1076,Z1076⟩,⟨(R u36 Z2037 36),(R Z6163 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2841 127),(R (R Z6990 u70 70) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7708,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),Z5416,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z6336,Z2156,Z2156⟩,⟨Z3068,Z7124,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4540 u32 32) u96 96),(R (R Z7834 u108 108) u116 116),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5729 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2374 u38 38),(R Z6564 u118 118),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),Z7231,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z864,Z4880,Z864,Z864⟩,⟨Z1809,Z5866,Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7353,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3747,(R Z7649 u116 116),(R u68 Z173 68)⟩,⟨(R u24 Z1092 24),Z5288,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2072 102),Z6207,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R (R Z7029 u70 70) u108 108) u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z4036,(R Z7728 u118 118),(R Z481 u12 12)⟩,⟨Z1300,(R (R Z5463 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2205,(R Z6431 u108 108),Z2205,Z2205⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7151 u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z713,Z4681,Z713,Z713⟩,⟨Z1507,(R (R Z5745 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2390,(R Z6594 u118 118),Z2390,Z2390⟩,⟨Z3264,Z7250,Z3264,Z3264⟩⟩,⟨⟨Z922,Z4901,Z922,Z922⟩,⟨(R u36 Z1832 36),(R Z6044 u70 70),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2595 49),(R (R Z6707 u116 116) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3551,(R (R Z7396 u116 116) u122 122),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z7480 u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z974,(R (R Z5143 u32 32) u96 96),Z974,Z974⟩,⟨(R u102 Z1952 102),(R (R Z6090 u70 70) u116 116),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2700,(R (R Z6912 u70 70) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z261,Z3811,(R Z7673 u108 108),Z261⟩,⟨(R Z1176 u88 88),(R Z5337 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z6254,Z2122,Z2122⟩,⟨Z2978,Z7056,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4302,(R (R Z7762 u108 108) u122 122),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1366,(R Z5566 u90 90),Z1366,Z1366⟩,⟨(R Z2265 u12 12),Z6495,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3177,(R (R Z7172 u118 118) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),Z4782,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5832,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z6631,Z2478,Z2478⟩,⟨Z3324,(R Z7283 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7594 u116 116),(R u65 Z32 65)⟩,⟨Z1046,Z5187,Z1046,Z1046⟩,⟨Z2010,Z6136,Z2010,Z2010⟩,⟨(R Z2777 u38 38),(R (R Z6977 u70 70) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R Z7692 u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1205 24),Z5400,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2144,Z6311,Z2144,Z2144⟩,⟨(R u63 Z3035 63),Z7110,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4471 u32 32) u96 96),(R (R Z7811 u108 108) u122 122),(R u15 Z619 15)⟩,⟨(R u76 Z1428 76),(R (R Z5656 u32 32) u96 96),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2349,Z6546,Z2349,Z2349⟩,⟨Z3219,Z7216,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z788 79),Z4847,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1755 102),Z5853,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2526 113),Z6659,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7335,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,Z7635,(R u1 Z103 1)⟩,⟨(R u24 Z1080 24),(R Z5232 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u36 Z2047 36),Z6172,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2850 127),(R (R Z6996 u70 70) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,Z7714,(R u65 Z441 65)⟩,⟨Z1287,(R Z5430 u90 90),Z1287,Z1287⟩,⟨Z2169,(R Z6344 u118 118),Z2169,Z2169⟩,⟨Z3085,Z7128,Z3085,Z3085⟩⟩,⟨⟨Z679,(R (R Z4548 u32 32) u96 96),(R (R Z7841 u116 116) u122 122),Z679⟩,⟨Z1483,(R (R Z5733 u32 32) u96 96),Z1483,Z1483⟩,⟨Z2378,Z6570,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R Z7235 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z887,Z4885,Z887,Z887⟩,⟨(R Z1813 u100 100),Z5870,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),(R (R Z6686 u108 108) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R Z7365 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3759,(R Z7655 u108 108),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1096,Z5294,Z1096,Z1096⟩,⟨Z2084,(R Z6215 u108 108),Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z7034 u70 70) u116 116) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4146 u32 32) u96 96),(R (R Z7732 u118 118) u122 122),(R Z485 u12 12)⟩,⟨Z1304,Z5499,Z1304,Z1304⟩,⟨Z2230,(R Z6442 u118 118),Z2230,Z2230⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7156 u118 118),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z720,Z4701,Z720,Z720⟩,⟨Z1517,(R (R Z5749 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u102 Z2394 102),Z6603,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R Z7256 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z937,(R (R Z5077 u32 32) u96 96),Z937,Z937⟩,⟨(R u36 (R Z1844 u4 4) 36),(R Z6060 u70 70),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u49 Z2607 49),(R Z6884 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3564,Z7426,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7568,(R u65 Z20 65)⟩,⟨(R u24 Z981 24),(R (R Z5147 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R Z6095 u70 70) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u49 Z2707 49),(R Z6921 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3817,(R Z7678 u108 108),(R Z273 u38 38)⟩,⟨Z1181,Z5360,Z1181,Z1181⟩,⟨Z2131,Z6270,Z2131,Z2131⟩,⟨Z2984,(R Z7081 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4328 u32 32) u96 96),(R (R Z7768 u118 118) u122 122),(R u79 Z555 79)⟩,⟨Z1371,(R Z5577 u90 90),Z1371,Z1371⟩,⟨Z2318,(R Z6514 u108 108),Z2318,Z2318⟩,⟨Z3188,Z7179,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z750 79),Z4795,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R Z2502 u108 108),(R Z6636 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3372,(R Z7287 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7614,(R u1 Z41 1)⟩,⟨Z1053,Z5192,Z1053,Z1053⟩,⟨Z2024,Z6148,Z2024,Z2024⟩,⟨(R u63 Z2811 63),(R (R Z6981 u70 70) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3866,Z7697,(R u24 Z369 24)⟩,⟨Z1242,Z5406,Z1242,Z1242⟩,⟨Z2148,Z6319,Z2148,Z2148⟩,⟨(R u127 Z3049 127),Z7114,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4527 u32 32) u96 96),(R Z7823 u108 108),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5660 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2355,(R Z6552 u108 108),Z2355,Z2355⟩,⟨(R Z3227 u118 118),Z7220,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4854 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R u113 Z2530 113),(R Z6667 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7341 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R Z7640 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,(R (R Z5260 u32 32) u96 96),Z1084,Z1084⟩,⟨(R Z2054 u38 38),Z6188,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2860,(R (R Z7006 u70 70) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R Z7718 u108 108),(R u65 Z450 65)⟩,⟨Z1292,Z5451,Z1292,Z1292⟩,⟨(R (R Z2185 u108 108) u122 122),Z6410,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3091,Z7133,Z3091,Z3091⟩⟩,⟨⟨Z690,(R (R Z4552 u32 32) u96 96),(R (R Z7845 u108 108) u122 122),Z690⟩,⟨Z1494,(R (R Z5737 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u102 Z2382 102),(R Z6581 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),Z7239,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z903,Z4891,Z903,Z903⟩,⟨(R u36 Z1819 36),(R Z5935 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2548 49),(R Z6692 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z7379,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,Z7661,(R u1 Z195 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5299,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2102,(R Z6221 u116 116),Z2102,Z2102⟩,⟨(R u49 Z2921 49),Z7041,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4210 u32 32) u96 96),(R Z7749 u108 108),(R u76 Z496 76)⟩,⟨Z1308,(R Z5531 u90 90),Z1308,Z1308⟩,⟨(R Z2240 u108 108),(R Z6448 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3136 63),(R Z7160 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4753,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1534,Z5817,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6610 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7264 u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z949,Z5087,Z949,Z949⟩,⟨(R Z1892 u38 38),(R Z6068 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6894 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R Z7577 u122 122),(R u65 Z24 65)⟩,⟨Z998,Z5174,Z998,Z998⟩,⟨Z1978,(R (R Z6100 u70 70) u122 122),Z1978,Z1978⟩,⟨(R u113 Z2739 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R Z7682 u116 116),(R u15 Z320 15)⟩,⟨(R u24 Z1188 24),(R (R Z5368 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨Z2989,Z7098,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7781 u122 122),(R u76 Z594 76)⟩,⟨Z1390,(R (R Z5601 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2328,(R Z6523 u116 116),Z2328,Z2328⟩,⟨Z3196,Z7184,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),Z4810,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6646 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R (R Z7291 u116 116) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R Z7623 u108 108),(R u1 Z45 1)⟩,⟨Z1071,(R Z5208 u90 90),Z1071,Z1071⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R Z6985 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3875,(R Z7702 u116 116),(R (R Z403 u70 70) u88 88)⟩,⟨Z1273,Z5411,Z1273,Z1273⟩,⟨Z2152,Z6324,Z2152,Z2152⟩,⟨(R u127 Z3057 127),Z7118,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4532 u32 32) u96 96),(R Z7827 u116 116),(R u79 Z648 79)⟩,⟨Z1466,(R (R Z5725 u32 32) u96 96),Z1466,Z1466⟩,⟨Z2364,(R Z6559 u116 116),Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7226 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4858 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,Z5862,Z1782,Z1782⟩,⟨(R u113 Z2534 113),(R Z6675 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,Z7349,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,Z7644,(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R (R Z5264 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2064,Z6198,Z2064,Z2064⟩,⟨(R u24 Z2874 24),(R (R Z7019 u70 70) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z465,(R (R Z4008 u32 32) u96 96),(R (R Z7724 u108 108) u116 116),Z465⟩,⟨Z1296,(R (R Z5459 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2191,Z6419,Z2191,Z2191⟩,⟨Z3095,(R Z7140 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z703,Z4654,(R (R Z7850 u116 116) u122 122),Z703⟩,⟨Z1499,(R (R Z5741 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2386,Z6588,Z2386,Z2386⟩,⟨(R u127 Z3259 127),(R Z7245 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z913,Z4897,Z913,Z913⟩,⟨(R u36 Z1824 36),(R Z6036 u70 70),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2567,(R (R Z6702 u116 116) u118 118),Z2567,Z2567⟩,⟨Z3545,(R Z7385 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3771,(R Z7665 u118 118),(R u65 Z232 65)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2108,(R Z6228 u118 118),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z7045,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4269 u32 32) u96 96),(R Z7754 u108 108),(R Z510 u90 90)⟩,⟨Z1313,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1313,Z1313⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨(R u127 Z3152 127),(R (R Z7164 u108 108) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4764,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5822,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z7274,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z964,(R Z5110 u90 90),Z964,Z964⟩,⟨(R u102 Z1899 102),(R Z6075 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2645 u116 116),(R Z6901 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3579,(R Z7443 u122 122),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R Z7469 u108 108),(R u1 Z6 1)⟩,⟨Z970,(R (R Z5140 u32 32) u96 96),Z970,Z970⟩,⟨Z1913,(R (R Z6084 u70 70) u108 108),Z1913,Z1913⟩,⟨(R u36 Z2666 36),(R Z6907 u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z244 u70 70),Z3795,(R Z7670 u116 116),(R Z244 u70 70)⟩,⟨Z1167,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1167,Z1167⟩,⟨Z2115,Z6246,Z2115,Z2115⟩,⟨Z2969,(R Z7050 u116 116),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z531 15),Z4290,(R Z7759 u108 108),(R u15 Z531 15)⟩,⟨Z1350,(R Z5559 u90 90),Z1350,Z1350⟩,⟨Z2254,(R Z6490 u122 122),Z2254,Z2254⟩,⟨(R u127 Z3164 127),(R Z7169 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4776,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,Z5828,Z1553,Z1553⟩,⟨Z2475,(R Z6624 u118 118),Z2475,Z2475⟩,⟨Z3320,Z7279,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7586 u118 118),(R u65 Z29 65)⟩,⟨Z1023,Z5184,Z1023,Z1023⟩,⟨Z2004,Z6130,Z2004,Z2004⟩,⟨Z2768,(R Z6974 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R (R Z7687 u118 118) u122 122),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),Z5393,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2141,(R Z6290 u122 122),Z2141,Z2141⟩,⟨(R u63 Z3023 63),(R Z7106 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R Z4428 u32 32) u96 96),(R (R Z7794 u116 116) u118 118),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1398,(R (R Z5606 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨Z3201,(R Z7199 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z767 15),Z4834,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u49 Z2519 49),(R Z6654 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R (R Z7631 u116 116) u122 122),(R u65 Z70 65)⟩,⟨(R u24 Z1077 24),(R Z5228 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2038,(R Z6164 u118 118),Z2038,Z2038⟩,⟨(R u127 Z2846 127),(R (R Z6991 u70 70) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R Z7709 u116 116),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5417,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2159,(R Z6338 u116 116),Z2159,Z2159⟩,⟨Z3071,(R Z7125 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4542 u32 32) u96 96),(R (R Z7835 u108 108) u118 118),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5730 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2375,(R Z6566 u122 122),Z2375,Z2375⟩,⟨(R u127 Z3248 127),Z7232,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z875,Z4881,Z875,Z875⟩,⟨Z1810,Z5867,Z1810,Z1810⟩,⟨Z2541,(R (R Z6682 u108 108) u118 118),Z2541,Z2541⟩,⟨Z3496,Z7355,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3749,(R Z7650 u118 118),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1093,Z5289,Z1093,Z1093⟩,⟨Z2076,Z6208,Z2076,Z2076⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z7030 u70 70) u108 108) u122 122),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z482 u12 12),Z4038,(R Z7729 u122 122),(R Z482 u12 12)⟩,⟨Z1301,Z5484,Z1301,Z1301⟩,⟨Z2212,(R Z6432 u108 108),Z2212,Z2212⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7153 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z716,Z4686,Z716,Z716⟩,⟨Z1508,(R (R Z5746 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u102 Z2391 102),(R Z6596 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3265 63),(R Z7252 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z934,(R Z5059 u90 90),Z934,Z934⟩,⟨(R u36 Z1835 36),(R Z6050 u70 70),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2596 49),(R (R Z6708 u116 116) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3553,(R (R Z7397 u118 118) u122 122),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7486 u116 116) u118 118),(R u1 Z15 1)⟩,⟨(R u24 Z975 24),(R (R Z5144 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1955 102),(R (R Z6091 u70 70) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2701 49),(R (R Z6914 u70 70) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3813,Z7674,(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R Z5339 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6256,Z2125,Z2125⟩,⟨Z2979,Z7057,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4325 u32 32) u96 96),(R Z7765 u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1367,(R Z5568 u90 90),Z1367,Z1367⟩,⟨Z2295,Z6503,Z2295,Z2295⟩,⟨Z3182,Z7176,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4788 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5833,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2479,Z6632,Z2479,Z2479⟩,⟨Z3325,(R (R Z7284 u108 108) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7596 u122 122),(R u65 Z34 65)⟩,⟨Z1048,Z5188,Z1048,Z1048⟩,⟨Z2013,Z6139,Z2013,Z2013⟩,⟨(R Z2778 u38 38),(R Z6978 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R Z7694 u116 116),(R u79 Z346 79)⟩,⟨(R (R u24 Z1208 24) u32 32),Z5401,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2145,Z6312,Z2145,Z2145⟩,⟨(R u63 Z3036 63),Z7111,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4472 u32 32) u96 96),(R (R Z7816 u116 116) u122 122),(R u15 Z621 15)⟩,⟨Z1429,(R (R Z5657 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2351,Z6547,Z2351,Z2351⟩,⟨(R (R Z3224 u118 118) u122 122),Z7217,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4851 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1756 102),Z5855,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z7338 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z7636,(R u1 Z104 1)⟩,⟨Z1081,(R Z5234 u90 90),Z1081,Z1081⟩,⟨(R u36 Z2048 36),Z6176,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2852 127),(R (R Z6998 u70 70) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R Z7715 u116 116),(R u65 Z446 65)⟩,⟨Z1289,(R (R Z5432 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2171,Z6402,Z2171,Z2171⟩,⟨Z3086,Z7130,Z3086,Z3086⟩⟩,⟨⟨Z685,(R (R Z4549 u32 32) u96 96),(R (R Z7842 u118 118) u122 122),Z685⟩,⟨Z1490,(R (R Z5734 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u102 Z2379 102),Z6572,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3252 127),(R Z7236 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z888,Z4886,Z888,Z888⟩,⟨(R Z1814 u100 100),Z5871,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),(R (R Z6687 u108 108) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,(R Z7367 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3760,(R Z7657 u116 116),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1107,Z5295,Z1107,Z1107⟩,⟨Z2089,(R Z6216 u108 108),Z2089,Z2089⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z7035 u70 70) u116 116) u122 122),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4148 u32 32) u96 96),Z7734,(R u76 Z486 76)⟩,⟨Z1305,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1305,Z1305⟩,⟨(R Z2236 u108 108),(R Z6444 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7157 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z721 u70 70),Z4710,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1518,(R (R Z5750 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2397,Z6604,Z2397,Z2397⟩,⟨(R u63 Z3270 63),(R Z7260 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z940,Z5081,Z940,Z940⟩,⟨Z1871,(R Z6062 u70 70),Z1871,Z1871⟩,⟨(R u49 Z2609 49),(R Z6888 u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3566,(R Z7429 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7571,(R u65 Z21 65)⟩,⟨(R u24 Z983 24),Z5168,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R Z6096 u70 70) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u49 Z2717 49),(R (R Z6929 u70 70) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3823,(R (R Z7679 u108 108) u116 116),Z300⟩,⟨(R u24 Z1183 24),(R (R Z5365 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2133,Z6272,Z2133,Z2133⟩,⟨Z2986,Z7095,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z4357,(R Z7773 u116 116),(R u79 Z556 79)⟩,⟨Z1381,(R Z5581 u90 90),Z1381,Z1381⟩,⟨Z2319,(R Z6515 u108 108),Z2319,Z2319⟩,⟨Z3189,Z7180,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z751 79),Z4796,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2503 u108 108),Z6639,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3373,(R Z7288 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7616 u118 118),(R u1 Z42 1)⟩,⟨Z1057,(R Z5194 u90 90),Z1057,Z1057⟩,⟨Z2025,(R Z6150 u108 108),Z2025,Z2025⟩,⟨(R u63 Z2814 63),(R Z6982 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u4 4),Z3868,Z7698,(R Z375 u4 4)⟩,⟨Z1247,Z5408,Z1247,Z1247⟩,⟨Z2149,Z6320,Z2149,Z2149⟩,⟨(R u127 Z3050 127),(R Z7115 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4528 u32 32) u96 96),(R (R Z7824 u108 108) u116 116),(R u79 Z645 79)⟩,⟨Z1447,(R (R Z5661 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2358,Z6555,Z2358,Z2358⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7222 u108 108),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4855 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),Z5859,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2531 113),(R Z6668 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7345,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7641 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1085,(R (R Z5261 u32 32) u96 96),Z1085,Z1085⟩,⟨(R u102 Z2058 102),Z6194,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u24 Z2863 24),(R (R Z7007 u70 70) u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3986,(R Z7720 u116 116),(R u65 Z452 65)⟩,⟨Z1293,(R (R Z5456 u32 32) u96 96),Z1293,Z1293⟩,⟨(R (R Z2186 u108 108) u122 122),Z6414,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3092,(R Z7134 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z691,Z4634,(R (R (R Z7846 u108 108) u116 116) u118 118),Z691⟩,⟨Z1495,(R (R Z5738 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R Z6583 u108 108),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z7241,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z906,Z4894,Z906,Z906⟩,⟨(R u36 Z1820 36),(R Z6030 u70 70),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2549 49),(R Z6695 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R Z7380 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,(R Z7662 u108 108),(R u1 Z200 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5300,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2104,(R Z6222 u116 116),Z2104,Z2104⟩,⟨Z2935,Z7042,Z2935,Z2935⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4211 u32 32) u96 96),(R Z7751 u116 116),(R u76 Z498 76)⟩,⟨Z1310,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1310,Z1310⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R u63 Z3139 63),(R Z7161 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4755,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1535,Z5818,Z1535,Z1535⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6611 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7269 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z950,(R (R Z5091 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1893 u38 38),(R Z6070 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z6896 u70 70) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3574,Z7437,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,Z7578,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5177,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1989,Z6104,Z1989,Z1989⟩,⟨(R u113 Z2744 113),(R (R Z6970 u70 70) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3837,(R Z7683 u118 118),(R u79 Z328 79)⟩,⟨(R u24 Z1189 24),(R (R Z5369 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2137,Z6280,Z2137,Z2137⟩,⟨Z2990,Z7100,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4402 u90 90),(R Z7787 u108 108),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1392,(R (R Z5602 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2339,Z6535,Z2339,Z2339⟩,⟨Z3197,(R Z7185 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),Z4812,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5844,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z6647 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R (R Z7292 u118 118) u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3703,(R (R Z7624 u108 108) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1072,(R (R Z5211 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2030,(R Z6158 u116 116),Z2030,Z2030⟩,⟨(R u127 Z2834 127),(R (R Z6987 u70 70) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z406,Z3876,(R Z7703 u118 118),Z406⟩,⟨Z1274,Z5412,Z1274,Z1274⟩,⟨Z2153,(R Z6330 u108 108),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z7120,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4536 u32 32) u96 96),(R (R Z7831 u116 116) u122 122),(R u79 Z656 79)⟩,⟨Z1468,(R (R Z5726 u32 32) u96 96),Z1468,Z1468⟩,⟨Z2367,(R Z6560 u116 116),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7227,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4876,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,Z5863,Z1783,Z1783⟩,⟨(R u113 Z2536 113),(R Z6676 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z7350 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,Z7645,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R (R Z5265 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2065,Z6200,Z2065,Z2065⟩,⟨(R u24 Z2875 24),(R (R Z7020 u70 70) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z476,Z4018,(R (R Z7725 u108 108) u118 118),Z476⟩,⟨Z1297,(R (R Z5460 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2193,Z6422,Z2193,Z2193⟩,⟨Z3096,(R Z7142 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z704,Z4661,(R (R Z7851 u118 118) u122 122),Z704⟩,⟨Z1500,(R (R Z5742 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2387,(R Z6590 u116 116),Z2387,Z2387⟩,⟨(R u127 Z3260 127),(R Z7246 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4898,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1826 36),(R Z6038 u70 70),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2577 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3546,(R (R Z7389 u108 108) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3773,(R Z7666 u122 122),(R u65 Z233 65)⟩,⟨(R u24 Z1130 24),Z5310,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z6232 u122 122),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z7046,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R (R Z4270 u32 32) u96 96),Z7755,Z512⟩,⟨Z1314,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨(R u36 Z2247 36),(R Z6474 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3153 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4765,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5824,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),(R Z7275 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z965,(R Z5111 u90 90),Z965,Z965⟩,⟨(R u102 Z1900 102),(R Z6078 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2655 36),(R Z6902 u70 70),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3589,Z7446,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33238 ok33238)
