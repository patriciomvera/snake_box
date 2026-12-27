import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 936846588960456724) (lf 57349)) (node (lf 1319055) (lf 6715371526736136437776) (lf 14765654072) (lf 1319055)) (node (lf 57729259970569) (lf 14965571592) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449731119) (lf 134154378182751) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3457393) (lf 93465736462372) (lf 2885787659)) (node (lf 31338833174537) (lf 12885688344) (lf 7748542346939895201862) (lf 31338833174537)) (node (lf 133605361377491) (lf 1098955282677751820) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 7248052232) (lf 16712114405) (lf 16712114405))) (node (node (lf 114358941237388) (lf 136352529055768) (lf 91263223595046) (lf 114358941237388)) (node (lf 12550856883) (lf 954868685393788968) (lf 12550856883) (lf 12550856883)) (node (lf 138003407855819) (lf 860285396503117862) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 1098987168514752520) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 1116999922454822970) (lf 1098989367538040880) (lf 1269787)) (node (lf 12685107357) (lf 102261024423994) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 12818677816) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 936852085981806604) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7453331363877431509012) (lf 1335435)) (node (lf 2214797329) (lf 9297942718657935556624) (lf 990899682778054716) (lf 2214797329)) (node (lf 7315480645) (lf 111063492804616) (lf 7315480645) (lf 7315480645)) (node (lf 13577312605488510992432) (lf 127556167499880) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 103358120001572) (lf 7453250302387237781643)) (node (lf 15570641062) (lf 756690504137375772) (lf 1044943972449714246) (lf 15570641062)) (node (lf 14832804051) (lf 1004411578487455764) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 103358119936008) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1116999920441557020) (lf 1044956070969933862) (lf 14161207443)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 882798991828877354) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 127558113624072) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 113262784528456) (lf 7453367409167124955186) (lf 14698111115)) (node (lf 516151) (lf 1080980471687282772) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 8560199054298754662412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 990900779605344276) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 1116971880478736400) (lf 945859283089244220) (lf 10773348921001831055364)) (node (lf 131405666967751) (lf 134148203995144) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 945832893064773640) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 107212047581200) (lf 909834881834975268) (lf 1171471)) (node (lf 1540266) (lf 963875883843239964) (lf 9003056054142271029322) (lf 1540266)) (node (lf 121510330671253) (lf 122605479493652) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 1098976173398310920) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670547) (lf 837765192699297838) (lf 1098971775352274986) (lf 117108525670547)) (node (lf 31339772715033) (lf 1080969475363045422) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 115455096930352) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 9002677717688710758412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 1117009268907638868) (lf 1098992670234017842) (lf 103914386186389)) (node (lf 1630403) (lf 119853210615880) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 114362497622086) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 81367081975828) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1044956069761974292) (lf 13356032135)) (node (lf 100617059360903) (lf 92363808899096) (lf 945870284111102020) (lf 100617059360903)) (node (lf 1728595) (lf 882782499154460684) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 120956211331080) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892968591) (lf 107212852920344) (lf 120959835652132) (lf 13892968591)) (node (lf 1071961176664260750) (lf 8855220874082240544808) (lf 1098993765584830546) (lf 1071961176664260750)) (node (lf 16644751572) (lf 111057050353700) (lf 16644751572) (lf 16644751572)) (node (lf 16980598971) (lf 120958896013320) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 927848737836482614) (lf 891820483057057840) (lf 14429642899)) (node (lf 103916399583387) (lf 1080969475899916342) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 120958225211442) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 76969572433932) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939732) (lf 702640708586242064) (lf 945863679390810168) (lf 8117414157133615939732)) (node (lf 47833655336967) (lf 1135026961187078234) (lf 47833655336967) (lf 47833655336967)) (node (lf 16846250187) (lf 120959835824202) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 7231889370199221420052) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 9002812830075578630164) (lf 155659)) (node (lf 1269903) (lf 756683908678221840) (lf 120960372588600) (lf 1269903)) (node (lf 6107553867) (lf 12818186248) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 1044950569250971730) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3178869) (lf 111055640854564) (lf 2885902347)) (node (lf 26940786647049) (lf 6443040792) (lf 945870284245319750) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 860278798225293332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298276040563618513108) (lf 114360349671432) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 878297595318222876) (lf 7231925408891845099558) (lf 1204243)) (node (lf 16308920467) (lf 1116998271979421736) (lf 16308920467) (lf 16308920467)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 1044946171204288520) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107144219) (lf 116561118134339) (lf 13959528496) (lf 6107144219)) (node (lf 139100906021021) (lf 116561118134344) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 882808887433527356) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 7748515293456293724172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 846758101054357524) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 864793392700669968) (lf 7748524327043827548220) (lf 12953329821)) (node (lf 182526178574404) (lf 115461539381256) (lf 182526178574404) (lf 182526178574404)) (node (lf 132507192074449) (lf 134153237332076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944059559941) (lf 3506557) (lf 13959102500) (lf 15944059559941)) (node (lf 32438747488267) (lf 6715398554930970476572) (lf 120960239353930) (lf 32438747488267)) (node (lf 121510330785989) (lf 114362028294164) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 13959036936) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 105564391890984) (lf 7231925411090868355114) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 7822239238048180518958) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 120959098241066) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 1099005860212703240) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 131954482479176) (lf 8560172053591711318066) (lf 15944730714125)) (node (lf 1564855) (lf 1080981571198910550) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 120959433171012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 1044949472155336716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3391835) (lf 936859783100186644) (lf 1105927)) (node (lf 30239724199943) (lf 981863890047156240) (lf 7453376426261984362564) (lf 30239724199943)) (node (lf 8781650092566125297862) (lf 105012755988492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 1098955282677071880) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 1044942872669356068) (lf 5301739535)) (node (lf 1433647) (lf 1135012669683630108) (lf 115462680445010) (lf 1433647)) (node (lf 1761367) (lf 12818186276) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 111055640920072) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295474325) (lf 105564793757742) (lf 107756703383600) (lf 14295474325)) (node (lf 1405154423445192728) (lf 1080959575597318190) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1892581) (lf 134153237332016) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 909804095509135372) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 1117010368419266646) (lf 1044956071775240242) (lf 121508719730843)) (node (lf 5704851525) (lf 1117024657037197384) (lf 5704851525) (lf 5704851525)) (node (lf 136905372803241) (lf 120959568175174) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244331) (lf 882786895388770324) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852209159) (lf 3309923) (lf 9003056024455457079316) (lf 40133852209159)) (node (lf 8486322024707362447522) (lf 1116985074618007576) (lf 1098992671441977412) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 909804096918732812) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 91262015537160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 14765654052) (lf 26939175854093)) (node (lf 62125695688745) (lf 819747495990444072) (lf 1099005860212736104) (lf 62125695688745)) (node (lf 2031830) (lf 122609640030244) (lf 2031830) (lf 2031830)) (node (lf 16846250171) (lf 891820483057057800) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 107214598307894) (lf 120959432949808) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 1080963973643829302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 105015977410616) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 120955674689548) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 837748699420622864) (lf 1098986069003108408) (lf 270363)) (node (lf 98531217785703672605851654) (lf 12818571312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 1044946171204460618) (lf 7584194667) (lf 7584194667)) (node (lf 3506487) (lf 846758097833033748) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 114359141859348) (lf 1204357)) (node (lf 1564823) (lf 6715398548333900709904) (lf 134155183489080) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 12818251784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1098993765584724050) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3252619) (lf 127550328537124) (lf 10403029131)) (node (lf 57727112224777) (lf 1117009263874179096) (lf 1098992671576195142) (lf 57727112224777)) (node (lf 1744981) (lf 105013293023252) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 882798990016725000) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 107215269888028) (lf 936856485773213734) (lf 5570207763)) (node (lf 16443220147) (lf 92365419773992) (lf 16443220147) (lf 16443220147)) (node (lf 139103053766869) (lf 120959098208294) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054572732) (lf 14765654024) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107389979) (lf 13087801440) (lf 1098993765584617520) (lf 6107389979)) (node (lf 16980123837) (lf 131954281152584) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 891820491177246788) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 936857583540027404) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 7748515297854340235284) (lf 2483101701)) (node (lf 319523) (lf 954868683783176208) (lf 8560199080687033729084) (lf 319523)) (node (lf 1695823) (lf 14765514760) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 76968229961736) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 86321394720907) (lf 3408255) (lf 7248216100) (lf 86321394720907)) (node (lf 11745452171) (lf 8855220867485170778140) (lf 990907380299087946) (lf 11745452171)) (node (lf 134704470319253) (lf 120959098060820) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 7248150536) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 92363809120296) (lf 936856486041649194) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 837765194645454894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 105015306240048) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 6936642381429482881036) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 990900781618610226) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 131954281152608) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129453998121) (lf 1044942872669577284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 8560235083095773691916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9002920916466635718676) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 756690501989793816) (lf 8560181070686570725444) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 860280996711710732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 801722100888010760) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 927848735286345744) (lf 114362497417252) (lf 9731956875)) (node (lf 61026049777679) (lf 1116978477548503068) (lf 134155184242804) (lf 61026049777679)) (node (lf 16577650899) (lf 105015977410596) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 127550328602632) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 963877534318641198) (lf 115454224302128) (lf 1677910035)) (node (lf 33539064487979) (lf 1080959575597514798) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 882810542271004722) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 1044912086343516172) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 1117012567442522202) (lf 882808885621522488) (lf 103914654638221)) (node (lf 116561454579844) (lf 1135020364117311566) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621465768) (lf 108864469827654) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3178801) (lf 120956211462164) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 882796790993436708) (lf 40134926016521)) (node (lf 1384489) (lf 95662343831576) (lf 9002956971651933814852) (lf 1384489)) (node (lf 102158438002440724053245970) (lf 120959097995276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 103358119837704) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035172900632860393480) (lf 13086818328) (lf 120960372588580) (lf 10035172900632860393480)) (node (lf 1369155862660497448) (lf 9150404808059149271080) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12765696389844703002650) (lf 127550328922148) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732084845) (lf 120959432949768) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143619751945) (lf 105565599850554) (lf 114362497417264) (lf 18143619751945)) (node (lf 1548349) (lf 1135007169977778230) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 108864469516344) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 882782497342423052) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1080943082922508304) (lf 1044943972181000248) (lf 221207)) (node (lf 1035945575865442498) (lf 105012755791880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 114359141793812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 81371108671508) (lf 1204359)) (node (lf 1318945) (lf 7895990169053459496976) (lf 7305793462074738245692) (lf 1318945)) (node (lf 981897982089117834) (lf 107758515421192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 14764834911) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3506553) (lf 909824986230177828) (lf 13624270987)) (node (lf 57728185999369) (lf 1117024657037197336) (lf 9002956972751445442630) (lf 57728185999369)) (node (lf 64327135043605) (lf 882786897200971796) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1044928579017981960) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 936859784308146214) (lf 10403094675)) (node (lf 16376103090) (lf 8855392010868080934952) (lf 16376103090) (lf 16376103090)) (node (lf 138553297944788) (lf 105014769352746) (lf 138553297944788) (lf 138553297944788)) (node (lf 1056863) (lf 120960372588552) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 138551351017507) (lf 1099005860212703280) (lf 14698127515)) (node (lf 16980091037) (lf 963883582840553550) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 909834883244310596) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 9002902897670079692812) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 1400995) (lf 1116998270368808976) (lf 1044949475376562236) (lf 1400995)) (node (lf 12322920488879339913230) (lf 12818677768) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 882782497342062600) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940485) (lf 107214061027363) (lf 114361826246692) (lf 9731940485)) (node (lf 15771984011) (lf 864793393505976348) (lf 1044956073385853002) (lf 15771984011)) (node (lf 16443416773) (lf 1044916484390510612) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 909824986230177800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981044251920580612) (lf 1080971124227833896) (lf 9002920928561263624234) (lf 10182981044251920580612)) (node (lf 855784546461073558) (lf 954868685796442158) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585337444088922144) (lf 107758515421232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 936830095748923404) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962124) (lf 1135020368882270286) (lf 8560199075189475590194) (lf 10478020867438799962124)) (node (lf 581699) (lf 1135039060378615920) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1098986069003329604) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 1098999264753647628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 114359142285332) (lf 11208351879)) (node (lf 96218610196615) (lf 783718697226534936) (lf 7748542345840383574084) (lf 96218610196615)) (node (lf 131955422773392) (lf 105012756152332) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 891794094777597960) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 107212048171024) (lf 108858899480612) (lf 11745222795)) (node (lf 96218744414351) (lf 6862972514117985091624) (lf 1044956073922723922) (lf 96218744414351)) (node (lf 16577650839) (lf 108864469516324) (lf 16577650839) (lf 16577650839)) (node (lf 8255135803) (lf 891816085010481160) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1135014320159031342) (lf 134148203675696) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 837769591081353270) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 909832140035276850) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 936839991353720844) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 138551552344160) (lf 1044938474622779448) (lf 121506572181645)) (node (lf 1630279) (lf 981902372954128470) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1099000917913403462) (lf 7315742763) (lf 7315742763)) (node (lf 3326257) (lf 7231871355800711905300) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760605869319544422404) (lf 3260781) (lf 91266713174052) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 105565598990360) (lf 1044942872938086468) (lf 57727112241189)) (node (lf 133605092925651) (lf 105012756578316) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549875) (lf 13958938632) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035244966473436856328) (lf 117660831105048) (lf 134155183489060) (lf 10035244966473436856328)) (node (lf 63225878470707) (lf 8855274917277769089064) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 134148203995172) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 114362497417224) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10330428900450345598996) (lf 963877535123947578) (lf 1098987168514752560) (lf 10330428900450345598996)) (node (lf 173731159187484) (lf 105565599301690) (lf 173731159187484) (lf 173731159187484)) (node (lf 7852564517) (lf 122609640030264) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 945832893065134092) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 6420169578360718196752) (lf 1044946171204288568) (lf 778263)) (node (lf 8486466157489704943750) (lf 81370235961352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 14967079120) (lf 7584211023) (lf 7584211023)) (node (lf 3178813) (lf 1098959680723877908) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 7748434233061047418900) (lf 155653)) (node (lf 1564833) (lf 6862945479326081286160) (lf 127557308317752) (lf 1564833)) (node (lf 1477237857281687560) (lf 105014500835336) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194347) (lf 120960373481554) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3482023) (lf 3758489636) (lf 5033271307)) (node (lf 57728185999399) (lf 131954281152536) (lf 990902981984075846) (lf 57728185999399)) (node (lf 120410953375891) (lf 105013292859412) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114389) (lf 134148203511816) (lf 16712114389) (lf 16712114389))) (node (node (lf 936836693155233932) (lf 138551552344088) (lf 114360349753382) (lf 936836693155233932)) (node (lf 12282388627) (lf 981890283158061096) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855771) (lf 105014500982822) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 114362765885448) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378259) (lf 1135014320964337722) (lf 115462680231984) (lf 1946378259)) (node (lf 16980091067) (lf 1080966172667084858) (lf 16980091067) (lf 16980091067)) (node (lf 134155989721284) (lf 134153237332024) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457297) (lf 8560136003903971360780) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3457357) (lf 936852086518677524) (lf 1597579)) (node (lf 6509830169) (lf 864791193677381648) (lf 8560172059089269456956) (lf 6509830169)) (node (lf 5033730061) (lf 111057050353672) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323242032) (lf 127550597431391) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1155085) (lf 3391869) (lf 107756703383588) (lf 1155085)) (node (lf 15570641062) (lf 8855193845887406506012) (lf 9003056051943247773766) (lf 15570641062)) (node (lf 14295916741) (lf 909832138022010900) (lf 14295916741) (lf 14295916741)) (node (lf 16577880279) (lf 107756703318024) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 120957420011558) (lf 12013756563)) (node (lf 31339772796967) (lf 9298275998224501112872) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297895580) (lf 891817740988891178) (lf 138553297895580) (lf 138553297895580)) (node (lf 909375) (lf 14764834824) (lf 909375) (lf 909375))) (node (node (lf 14698373275) (lf 116553870278691) (lf 936856486578520114) (lf 14698373275)) (node (lf 516143) (lf 1117009268706312276) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 945863680263340100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 9002920912068589207564) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 8560181044298291658772) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 1134986279256653840) (lf 1044956072446328892) (lf 10773348921001831055364)) (node (lf 114912858267791) (lf 134155384815624) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332435) (lf 120955674394632) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 114362363183140) (lf 1140973579)) (node (lf 1392780) (lf 105563586035740) (lf 1098989367538319434) (lf 1392780)) (node (lf 134705007206549) (lf 1098983322371915796) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130805) (lf 103358120001544) (lf 16712130805) (lf 16712130805))) (node (node (lf 14295408787) (lf 878304193596047406) (lf 882803388063301680) (lf 14295408787)) (node (lf 66524279136297) (lf 1116998272382074926) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 14765514800) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 76969572335628) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 981902379597906006) (lf 990907378688475186) (lf 121506572230805)) (node (lf 1663171) (lf 131948912312392) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 945864786217418822) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 801722100888141844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 891803995751956615) (lf 3195235) (lf 120956212051988) (lf 891803995751956615)) (node (lf 127005875364007) (lf 954855485616750616) (lf 120960239304772) (lf 127005875364007)) (node (lf 50033618231379) (lf 891817738975625228) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 1044916484389896200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7600842263877932630150) (lf 92361661374488) (lf 1044946171204288548) (lf 7600842263877932630150)) (node (lf 1071961176664227982) (lf 9150368779262130241576) (lf 127558113656936) (lf 1071961176664227982)) (node (lf 1753300) (lf 13959421988) (lf 1753300) (lf 1753300)) (node (lf 16846315739) (lf 1044938474622779400) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 909834881834975280) (lf 12282159239)) (node (lf 138001394393259) (lf 1116998272918945846) (lf 138001394393259) (lf 138001394393259)) (node (lf 1597603) (lf 1044940128856637490) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 882782497342357516) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939724) (lf 756683904919994384) (lf 120959432949816) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 1135039055815114848) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 122610312101962) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 990885386442326036) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 882786895388934164) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 8855193839290336739344) (lf 1098993765584617528) (lf 1564827)) (node (lf 7181295691) (lf 14965669896) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 115461539594322) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3277173) (lf 13959036964) (lf 5033385995)) (node (lf 57727649128485) (lf 131948912115736) (lf 120960239321158) (lf 57727649128485)) (node (lf 8929188018558074372242) (lf 860280997248581652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 120957419438088) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 878301993364799516) (lf 9002812839971183280166) (lf 1543675923)) (node (lf 133602945163411) (lf 1135012670488936488) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 909832139229970470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 111057922768904) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644179) (lf 116561320345684) (lf 134154378182704) (lf 3959644179)) (node (lf 1581245) (lf 117660629778504) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 114361826533436) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 990899679556829196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7305793440084505690132) (lf 1089541)) (node (lf 12953329809) (lf 837748700360425488) (lf 8560181066288524214332) (lf 12953329809)) (node (lf 182523896823820) (lf 115455096930312) (lf 182523896823820) (lf 182523896823820)) (node (lf 141303419314385) (lf 134148204101727) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1946296333) (lf 3539325) (lf 115454224302116) (lf 1946296333)) (node (lf 10994736874783047434250) (lf 6862972507520915324956) (lf 1044949476316086346) (lf 10994736874783047434250)) (node (lf 134705007206611) (lf 114359142178836) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 115454224236552) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 107215269986344) (lf 9002812842170206535722) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 8855256906177794457646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778319) (lf 1044940128319766570) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 134148204101640) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025429) (lf 136352529055816) (lf 9002893911361545863218) (lf 33537051025429)) (node (lf 1564847) (lf 1135024766727454806) (lf 1564847) (lf 1564847)) (node (lf 66527500738633) (lf 122610312052804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473695) (lf 114358605414412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3473755) (lf 990902978628632596) (lf 1006706695)) (node (lf 56628540203047) (lf 1080943082923098128) (lf 936857587298123844) (lf 56628540203047)) (node (lf 8191291231262545068174) (lf 76972189581324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 81366276538376) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 878304191582781456) (lf 107759387836452) (lf 3154239499)) (node (lf 26941189349415) (lf 927827290380369948) (lf 1098993771758911570) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 105015306240036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 13959102472) (lf 16712114409) (lf 16712114409))) (node (node (lf 14295408773) (lf 107215270035502) (lf 108856349229104) (lf 14295408773)) (node (lf 1405189058262908968) (lf 1116988373153153070) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1925349) (lf 134148203995184) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 114358604824588) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 1135024766928781398) (lf 1098999267303784498) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 1135039055815114824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465828) (lf 120959567388742) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 891794094777729044) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 1098959680724369428) (lf 40133315338245)) (node (lf 8486285992611741450374) (lf 1134999473395925016) (lf 990907379896434756) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 114358605307916) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681444) (lf 93461307228168) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26939175854089) (lf 107214597963800) (lf 127557308317732) (lf 26939175854089)) (node (lf 62125695688721) (lf 7600878305864728363048) (lf 62125695688721) (lf 62125695688721)) (node (lf 2031828) (lf 14765514788) (lf 2031828) (lf 2031828)) (node (lf 16846119099) (lf 909834881834975240) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 1044942872669356080) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 1116992771199664182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 107764957872184) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 76973062094860) (lf 3482023) (lf 3482023))) (node (node (lf 270359) (lf 105562780139536) (lf 114362497417272) (lf 270359)) (node (lf 98531217821732469624815622) (lf 12818571320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501035) (lf 111063493083210) (lf 8389501035) (lf 8389501035)) (node (lf 3522871) (lf 882786895388868628) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 945837291111645204) (lf 1335429)) (node (lf 1564815) (lf 6862972500923845558288) (lf 127550597431352) (lf 1564815)) (node (lf 129207314800843) (lf 14965735432) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 127558114336872) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3375481) (lf 7248150564) (lf 11476770955)) (node (lf 31339370061833) (lf 1135023662652096536) (lf 990907380030652486) (lf 31339370061833)) (node (lf 64327135158341) (lf 122605479067668) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 891806189405683720) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 107212853280796) (lf 990899681301659686) (lf 5570256915)) (node (lf 16443138197) (lf 1080956277062434856) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 1044940128051331110) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609204125884) (lf 127557308317704) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361555) (lf 131954281570416) (lf 127558113624112) (lf 10537361555)) (node (lf 139101174472861) (lf 136352327729224) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 891820484734795844) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 7748524300655548481548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 990899680093700116) (lf 4630585349)) (node (lf 352291) (lf 963875883037933584) (lf 909830486070214716) (lf 352291)) (node (lf 61028197556295) (lf 14764728328) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731804368) (lf 765688905285599240) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9731940491) (lf 3473791) (lf 134148203675684) (lf 9731940491)) (node (lf 15772016811) (lf 9150368772665060474908) (lf 8560235117180634153034) (lf 15772016811)) (node (lf 14832804037) (lf 120956211945492) (lf 14832804037) (lf 14832804037)) (node (lf 70926621122617) (lf 134148203610120) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46731190542357) (lf 927848736896958504) (lf 8560172049193664806954) (lf 46731190542357)) (node (lf 100617327796375) (lf 8855274920576303972398) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637217886) (lf 12818251824) (lf 193522637217886) (lf 193522637217886)) (node (lf 2056431) (lf 7231790286609372577804) (lf 2056431) (lf 2056431))) (node (node (lf 85835946946058649289785356) (lf 113262784675918) (lf 9002902918560800620594) (lf 85835946946058649289785356)) (node (lf 140750441922720) (lf 136352327729248) (lf 140750441922720) (lf 140750441922720)) (node (lf 66527500509225) (lf 107764958199876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 945832894810177548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 945870280889876500) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 783712100156669976) (lf 891820485607211076) (lf 88859811084653856798556166)) (node (lf 132505178595473) (lf 765688908842614796) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 81367618715656) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 954870333050617872) (lf 945864778902454308) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 963856088607408156) (lf 127557308350568) (lf 91277957943850287122169870)) (node (lf 14430134423) (lf 107764957872164) (lf 14430134423) (lf 14430134423)) (node (lf 8389615723) (lf 7248216072) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 107214061436974) (lf 14764408880) (lf 1677910023)) (node (lf 32439015923739) (lf 9150666020136072118318) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 76973061996556) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 891816085010481208) (lf 121506840682637)) (node (lf 125357547602052) (lf 963886874932985940) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621449384) (lf 108858899685446) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3211569) (lf 1044916484390027284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 114360349671460) (lf 40134926082057)) (node (lf 26940786663461) (lf 1080959575597105176) (lf 1044956072983199812) (lf 26940786663461)) (node (lf 102158438020455122562727954) (lf 120955675074572) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 107756703219720) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035244958226898321416) (lf 113262784528408) (lf 115455969345572) (lf 10035244958226898321416)) (node (lf 11216124826914795094032) (lf 864793394311282728) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12765696389844702937114) (lf 12818677796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727732019261) (lf 1044942872669356040) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338296188949) (lf 107215270133818) (lf 120959567183920) (lf 31338296188949)) (node (lf 68723570860061) (lf 105565599105082) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 122608834625592) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 891789696731381772) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1116971880478343184) (lf 108858899480632) (lf 221199)) (node (lf 963883583311200390) (lf 76972189384712) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 1099000918181838922) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 945837291111579668) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1098959680723943444) (lf 1335431)) (node (lf 2214830105) (lf 783705506442493968) (lf 7453367414664683094076) (lf 2214830105)) (node (lf 1053955576127045770) (lf 122608700391432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 14967079020) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3539321) (lf 945853783786012708) (lf 11476885643)) (node (lf 1384614) (lf 6420223628153316507676) (lf 1044956073117417542) (lf 1384614)) (node (lf 1531287650685304900) (lf 1004410478975811604) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712130803) (lf 93465736462344) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 8560199068592405823526) (lf 12013707411)) (node (lf 16376021140) (lf 1080956277062631464) (lf 16376021140) (lf 16376021140)) (node (lf 121510666338460) (lf 860285396771553322) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007735) (lf 1044950569250865160) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 138551351337084) (lf 134148204101680) (lf 12550627475)) (node (lf 16980091037) (lf 113262583349326) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 114362363183167) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 936859782563315724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 7453376399873705295892) (lf 2483200005)) (node (lf 1466531) (lf 1135012668878323728) (lf 114361826639932) (lf 1466531)) (node (lf 114912858300615) (lf 7248535560) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 891789696731021320) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 107214597963811) (lf 120958896013348) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 105563585839132) (lf 120959835930698) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 1044957719029415956) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164280) (lf 114361155076104) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981046450943836164) (lf 1116999921246863400) (lf 1044949474168602666) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 963875885051199534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585337444088922144) (lf 108864469516336) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023615) (lf 990873291277369356) (lf 2023615) (lf 2023615))) (node (node (lf 10478020865789331144716) (lf 981901280086278228) (lf 9002920932959310135346) (lf 10478020865789331144716)) (node (lf 614467) (lf 1135043458425127032) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 1099000917779185732) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 1044912086612508684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 1098992668220751892) (lf 13355835527)) (node (lf 127005338443943) (lf 819747494782369816) (lf 990902981849858116) (lf 127005338443943)) (node (lf 131955422773392) (lf 860290892316508172) (lf 131955422773392) (lf 131955422773392)) (node (lf 9224480056519836713138) (lf 909808493555515400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 1098987168514752548) (lf 13892706443)) (node (lf 131403384971431) (lf 864786797241417768) (lf 120960372801618) (lf 131403384971431)) (node (lf 135804116164807) (lf 108858027065380) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 909830483788398600) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659591) (lf 878304194132918326) (lf 114361826246704) (lf 5838659591)) (node (lf 94905178124557991190806554) (lf 105565330669622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 114361155444786) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 7305676342096147333132) (lf 17248952513) (lf 17248952513))) (node (node (lf 121508719730837) (lf 1117024662070427760) (lf 891820483057057848) (lf 121508719730837)) (node (lf 47834058006599) (lf 1080981565830070358) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 114362766057546) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 990883187419037716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 882798990016725028) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 102259413696536) (lf 9003056050843736145988) (lf 31339370061863)) (node (lf 118211795902611) (lf 76973062479884) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662549) (lf 115454224138248) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 119859854393368) (lf 127550597431332) (lf 114908697059469)) (node (lf 11289668611578869858322) (lf 9150422822457658785832) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 134155384815652) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619388) (lf 945864778902454280) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330428896601853558792) (lf 981891933633462330) (lf 114362765885488) (lf 10330428896601853558792)) (node (lf 12953559227) (lf 1080969476168351802) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 14765514808) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 120955674755084) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 864776900026007568) (lf 111057922768952) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 122605478772744) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584210991) (lf 127557308317791) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 7231925398996240449556) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 990889784488902676) (lf 90119)) (node (lf 1826977) (lf 864783497095872528) (lf 13959528504) (lf 1826977)) (node (lf 1477237857281671176) (lf 91265840758792) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194343) (lf 120960372695122) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3506545) (lf 107756703318052) (lf 2885804043)) (node (lf 57727112241161) (lf 136352327729176) (lf 8560199086184591867974) (lf 57727112241161)) (node (lf 133605092909203) (lf 81370236092436) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 91262686642184) (lf 16980549861) (lf 16980549861))) (node (node (lf 114359947894926) (lf 756694358065217564) (lf 1044926379994775590) (lf 114359947894926)) (node (lf 16308953267) (lf 105564391342120) (lf 16308953267) (lf 16308953267)) (node (lf 138003407790235) (lf 860290894061338662) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719069) (lf 945866977925742600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 13087801416) (lf 14765654064) (lf 1946378251)) (node (lf 12685107357) (lf 1116994970222919738) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 134155384815672) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 7305793435686459179020) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3359055) (lf 990895282047123476) (lf 1335443)) (node (lf 6509830161) (lf 819734301850910736) (lf 882808888305942588) (lf 6509830161)) (node (lf 7315480589) (lf 13959159816) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323209264) (lf 1099005865245966440) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 15944059559947) (lf 3416479) (lf 108856349229092) (lf 15944059559947)) (node (lf 1900713) (lf 9150341751067296202780) (lf 1098987168515063878) (lf 1900713)) (node (lf 16443416787) (lf 909808494965243924) (lf 16443416787) (lf 16443416787)) (node (lf 16577880247) (lf 108856349163528) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 1044926380263669798) (lf 14161240211)) (node (lf 65424767508531) (lf 864791195690647598) (lf 65424767508531) (lf 65424767508531)) (node (lf 794719) (lf 909832139498405930) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 134155183489032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 119859854393416) (lf 7748515314347014651954) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1135023667215827028) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1004418178778546244) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 945870280353005580) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 891794097328144404) (lf 13221666949)) (node (lf 1315106069256880132) (lf 9298113855443775946768) (lf 1044938474891575356) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 860268902083624972) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 1044912086343319560) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 756683906732064784) (lf 945863679390810148) (lf 1140973575)) (node (lf 12617859212) (lf 1080969474155085852) (lf 120960373620818) (lf 12617859212)) (node (lf 134704470204565) (lf 105014500835364) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130793) (lf 107756703383560) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312389) (lf 105564793585699) (lf 114361155076144) (lf 10537312389)) (node (lf 66524279136281) (lf 1135012670891589678) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 127556167467056) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 882782497342259212) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 117660831187030) (lf 8560235103986494619698) (lf 103914386186381)) (node (lf 1728707) (lf 136347495694408) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 945864779774967878) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 81367618846740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 1098999265290518548) (lf 13745036271623)) (node (lf 127005875298439) (lf 92365419511832) (lf 1044949475913433156) (lf 127005875298439)) (node (lf 63227757764691) (lf 891789698409218060) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 81371108376584) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 92363473354776) (lf 111057922768932) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9297942731852075089960) (lf 1099005867192123496) (lf 8781505959233624260750)) (node (lf 16644751572) (lf 115461539381284) (lf 16644751572) (lf 16644751572)) (node (lf 16846315707) (lf 103361341259784) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 114362363183152) (lf 14429642887)) (node (lf 102816351084699) (lf 1135012671428460598) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 105015306715186) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 909804095509233676) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 783705503086870544) (lf 1044942872669356088) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 9298276037806919712880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 1044946171204288575) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 765693307761541140) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 891794094777892884) (lf 1106053)) (node (lf 1826971) (lf 9150341744470226436112) (lf 127558113624120) (lf 1826971)) (node (lf 7181393995) (lf 105015306240008) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 115455969452114) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3309941) (lf 115454224236580) (lf 5033517067)) (node (lf 31338833158153) (lf 136347495497752) (lf 1044949476047650886) (lf 31338833158153)) (node (lf 8929206032956583854226) (lf 105013292957716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147507) (lf 1044926379994693640) (lf 8121147507) (lf 8121147507))) (node (node (lf 1812111379) (lf 878304192388087836) (lf 882796790993584166) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 927833887450136616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 945860936248999974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 1098989367538040840) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644171) (lf 117660831973462) (lf 120960372588592) (lf 3959644171)) (node (lf 12953559197) (lf 119859653066824) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 120959098388540) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 8560172032700990390284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3539279) (lf 7453367392674450538516) (lf 872488965)) (node (lf 105563922071696) (lf 105562780532752) (lf 936859785784541244) (lf 105563922071696)) (node (lf 182526178574348) (lf 122609640030216) (lf 182526178574348) (lf 182526178574348)) (node (lf 140753663541480) (lf 134155384815724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946263557) (lf 3359103) (lf 14764408868) (lf 1946263557)) (node (lf 10994736881380117200906) (lf 864786796436111388) (lf 114362766164042) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 945860935041040404) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 14764343304) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 92363808899107) (lf 114360618254378) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 864793394713935918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 105014769844266) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 666609713080860684) (lf 2105567) (lf 2105567))) (node (node (lf 33537051025421) (lf 138551552344136) (lf 7453376416366379712562) (lf 33537051025421)) (node (lf 106115624304800) (lf 119859653115994) (lf 106115624304800) (lf 106115624304800)) (node (lf 66528037642313) (lf 1044942872669356095) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 1098992667683880972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 8560199058696801173524) (lf 2617319431)) (node (lf 56628003266567) (lf 9150666003643397701648) (lf 7748524331441874059332) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 122604942032908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 765693303332175880) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239495) (lf 107215269789712) (lf 1098986069003108388) (lf 3154239495)) (node (lf 26941189349391) (lf 85768350007324) (lf 127558114476136) (lf 26941189349391)) (node (lf 12618104422856248573974) (lf 122607492284452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 115454224302088) (lf 17249018089) (lf 17249018089))) (node (node (lf 954848892909928580) (lf 107214061240366) (lf 111055640920112) (lf 954848892909928580)) (node (lf 1405189058262794264) (lf 1135002771931070510) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1990885) (lf 105015306289202) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945832893064970252) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638229) (lf 119859854442586) (lf 9003056040948131495986) (lf 103914654638229)) (node (lf 125908377182341) (lf 1135043453861691464) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461608) (lf 1044943978019749958) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326251) (lf 909808493555646484) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 91262686642212) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 837765192095219736) (lf 8560235113882099269700) (lf 8486322021408760414342)) (node (lf 102158438020456222141603906) (lf 945860934504169484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 3221520392) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 26939175837705) (lf 107214866432024) (lf 13959528484) (lf 26939175837705)) (node (lf 62125695639569) (lf 819747497601056808) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 14764728356) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 114362363183112) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301653) (lf 1116999922186387510) (lf 107759387836464) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 1135007169977581622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 107758515421240) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 936846588423585804) (lf 3383707) (lf 3383707))) (node (node (lf 270351) (lf 79169669234704) (lf 945864778902454328) (lf 270351)) (node (lf 98531217821735768159698950) (lf 107764958093380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 111057922941002) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211577) (lf 891794094777827348) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 120956211626004) (lf 1597573)) (node (lf 1826959) (lf 864786795630805008) (lf 1099005860212703288) (lf 1826959)) (node (lf 129206509461643) (lf 105015977410568) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 127558113624159) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3424633) (lf 134148203610148) (lf 13624254603)) (node (lf 57728186064937) (lf 119853210615832) (lf 8560235114981610897478) (lf 57728186064937)) (node (lf 46734814781461) (lf 860290892853379092) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 114360618139656) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 8560181054193896308774) (lf 5570453523)) (node (lf 16443220117) (lf 1116985074618269736) (lf 16443220117) (lf 16443220117)) (node (lf 139103053766813) (lf 105014501408806) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 13959528456) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 131954483134576) (lf 14764834864) (lf 10537361547)) (node (lf 1548445) (lf 138551351017544) (lf 1548445) (lf 1548445)) (node (lf 15638257863) (lf 1004411581708681284) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 990900779068473356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 417827) (lf 105562780729360) (lf 945870283574231100) (lf 417827)) (node (lf 12322848423038629232654) (lf 127556167467016) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663492304) (lf 76969035268104) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10537246859) (lf 3506559) (lf 882808885621522468) (lf 10537246859)) (node (lf 12550758539) (lf 864791194482688028) (lf 945866979670638666) (lf 12550758539)) (node (lf 16443482325) (lf 122610311659540) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 97860293378056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 92369916264488) (lf 936857585553293354) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 9297996778346138517550) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818464) (lf 105015977410608) (lf 193520556818464) (lf 193520556818464)) (node (lf 2056383) (lf 7305577262904345001996) (lf 2056383) (lf 2056383))) (node (node (lf 10477894764999764770828) (lf 1080977173353726030) (lf 7748542335944778924082) (lf 10477894764999764770828)) (node (lf 1597507) (lf 138551351017568) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 107759388057668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 1044956069225103372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 120960238911508) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 105563585478680) (lf 9002902928456405270596) (lf 88859811120682653817520134)) (node (lf 16107839694) (lf 860285394758287372) (lf 16107839694) (lf 16107839694)) (node (lf 16846315731) (lf 846758097832804360) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 120959567183908) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 9150666010240467468316) (lf 1099005866386817128) (lf 91277957943850287122137102)) (node (lf 16577650887) (lf 107758515421220) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 134148203675656) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 1080971124630487086) (lf 127550328602672) (lf 3691192343)) (node (lf 67623924949035) (lf 9298239972726016966702) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1098955282677268492) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719763613) (lf 131954482479200) (lf 114361826246712) (lf 121508719763613)) (node (lf 1026937276495052932) (lf 981901273442500692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1098987173548294214) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 81371108507668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 120957419438116) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 105565330522136) (lf 120959433277508) (lf 31338833174565)) (node (lf 102158438020456222074355730) (lf 1044940126306500620) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320661) (lf 108856349065224) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035244966473436872716) (lf 116561319460888) (lf 127558113624100) (lf 10035244966473436872716)) (node (lf 1369155862660448272) (lf 837761894499958824) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510733439179) (lf 7248535588) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558125) (lf 107759387836424) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 927848738104918074) (lf 1044943972181000240) (lf 31337759285257)) (node (lf 173726931304476) (lf 954868686601748538) (lf 173726931304476) (lf 173726931304476)) (node (lf 7315693605) (lf 13959422008) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 909804095509299212) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 1134986279256260624) (lf 1098987168514752568) (lf 188431)) (node (lf 1035941177349128326) (lf 81368088477704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 115462680338514) (lf 7584211051) (lf 7584211051)) (node (lf 3440955) (lf 120956211560468) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 7231970434992514236436) (lf 1597575)) (node (lf 2214830097) (lf 8855220860888101011472) (lf 936856487249608764) (lf 2214830097)) (node (lf 1053962173196812426) (lf 108864469516296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 134155184103540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624369291) (lf 3187075) (lf 120958224842788) (lf 13624369291)) (node (lf 15570641062) (lf 6862945485923151052828) (lf 120959567495238) (lf 15570641062)) (node (lf 1531270608053633044) (lf 891817739512496148) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 97859890708488) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 107212853477404) (lf 1044949473900167206) (lf 14161191059)) (node (lf 134153036513428) (lf 1116985074618466344) (lf 134153036513428) (lf 134153036513428)) (node (lf 1135028616763703452) (lf 105014769418282) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007727) (lf 115455969345544) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 138551351017539) (lf 882803388063350834) (lf 14698111123)) (node (lf 1564735) (lf 1135020368680943694) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 114362364190788) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7748542315054057996300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 936857584076898324) (lf 4630683653)) (node (lf 1315073083908046852) (lf 79171280240656) (lf 1098992670905106492) (lf 1315073083908046852)) (node (lf 131405666967755) (lf 134148203733000) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 909804095508938760) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 117660831105059) (lf 1044938474622779428) (lf 10537246853)) (node (lf 12684976269) (lf 927847086824210460) (lf 1098999268914397258) (lf 12684976269)) (node (lf 16443416725) (lf 105013293449236) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 945853783786012680) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187332) (lf 878301994572759086) (lf 990907378151604266) (lf 10182981046451145187332)) (node (lf 1107989974220161174) (lf 981890283560714286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843877) (lf 13959159856) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 8559955859918876213260) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799912972) (lf 116561319559252) (lf 945870282903142450) (lf 10478020867438799912972)) (node (lf 680003) (lf 116554675683400) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 909835989198389318) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 9003056020057410568204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 990907376675209236) (lf 11208417415)) (node (lf 100616656707719) (lf 837761893560287256) (lf 8560199085085080240196) (lf 100616656707719)) (node (lf 131955422773392) (lf 846753702135431180) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 114359141564424) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 1116999919636250640) (lf 114362765885476) (lf 11745222791)) (node (lf 855780147877691534) (lf 783718698971414568) (lf 1098999269451268178) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 122608834625572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 114361826246664) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 107215270101046) (lf 120958896013360) (lf 5838921751)) (node (lf 103916399648939) (lf 954868686333313078) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 945860937054306354) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281792) (lf 936842190377009164) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121508719730829) (lf 1135039060579942512) (lf 909834881834975288) (lf 121508719730829)) (node (lf 56630151028807) (lf 1135024762163822678) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943819) (lf 945866985240674378) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 747678909252026388) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 891806189405683748) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 12885491736) (lf 1098986069003436100) (lf 26940786663433)) (node (lf 133605361361107) (lf 1098955282677489676) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 14764245000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114909770817677) (lf 13087014936) (lf 1099005860212703268) (lf 114909770817677)) (node (lf 11289920813158002606098) (lf 105564391145512) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 860280998456541222) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553852) (lf 120959567183880) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10330428900450345598984) (lf 107214866743354) (lf 1044946171204288560) (lf 10330428900450345598984)) (node (lf 12953559227) (lf 1116998273187381306) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 127556167467064) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 76973062160396) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 702640711539064848) (lf 1098989367538040888) (lf 1319067)) (node (lf 40136939708425) (lf 12818087944) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 127558315802728) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 7305712375291212873748) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 8560090972305744085012) (lf 155655)) (node (lf 1269911) (lf 756683907067609104) (lf 134154378182712) (lf 1269911)) (node (lf 1663051) (lf 105014769303560) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 1044950575089516626) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 3539313) (lf 108856349163556) (lf 5033287691)) (node (lf 31339370061861) (lf 138551351017496) (lf 9002920943954426413126) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 122605478903828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549845) (lf 91263223513096) (lf 16980549845) (lf 16980549845))) (node (node (lf 114359947894924) (lf 878294296783290396) (lf 91266713255974) (lf 114359947894924)) (node (lf 16308986035) (lf 1080969474960392232) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 882810541465698342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 120959835652104) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959660571) (lf 113262785462350) (lf 127557308317744) (lf 3959660571)) (node (lf 16980091067) (lf 981886979791339578) (lf 16980091067) (lf 16980091067)) (node (lf 7449944167) (lf 882810542942093372) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 936856484028383244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3408207) (lf 8560136008302017871892) (lf 1597587)) (node (lf 10805813393) (lf 8855256889685120040976) (lf 936857586761252924) (lf 10805813393)) (node (lf 7315431437) (lf 13959421960) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132188991536) (lf 1099005860212703327) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1946263563) (lf 3441021) (lf 111055640920100) (lf 1946263563)) (node (lf 1400875) (lf 9297915703657241051164) (lf 945870284513755210) (lf 1400875)) (node (lf 14295916693) (lf 1004413777510744084) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 111055640854536) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 878304193193394216) (lf 1098969576329019430) (lf 14161436819)) (node (lf 30239992635415) (lf 819750794525327406) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 945860936517435434) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 127550597431304) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 13087014984) (lf 990899682106966066) (lf 1286173)) (node (lf 1564859) (lf 117660629860438) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 120959433957444) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 120960238845964) (lf 3408159) (lf 3408159)))) (node (node (node (lf 107762072780933) (lf 3359067) (lf 9002902902068126203924) (lf 107762072780933)) (node (lf 1368103) (lf 963849491537641488) (lf 9003056046445689634876) (lf 1368103)) (node (lf 113813078204559) (lf 666609717040283660) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 76973061799944) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 120959432949796) (lf 3154255887)) (node (lf 1540236) (lf 1116998271174115356) (lf 1044950576230367314) (lf 1540236)) (node (lf 9003002017000365523092) (lf 105014769303588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283625) (lf 108856349229064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117108525670533) (lf 105564794544174) (lf 1098976173398310960) (lf 117108525670533)) (node (lf 66524279021593) (lf 95663954657326) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 127550328922160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 891789696731217932) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 9002956961756329164850) (lf 121506572230797)) (node (lf 1613893) (lf 138546787385416) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 1004418178912763974) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195179) (lf 846758097832935444) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133315338247) (lf 3260771) (lf 1044916484659019796) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 1080956277062172696) (lf 114362363510852) (lf 6715398561535624495238)) (node (lf 63228026200147) (lf 909832137485139980) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 1098959680723648520) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 107213658325016) (lf 1098989367538040868) (lf 9346855575561)) (node (lf 26941189333009) (lf 864791195287994408) (lf 134155183489132) (lf 26941189333009)) (node (lf 16644751572) (lf 115455096930340) (lf 16644751572) (lf 16644751572)) (node (lf 16846250203) (lf 1098981670956531720) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 945863679390810160) (lf 14429905047)) (node (lf 138001260109995) (lf 100062001168438) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1098983324385181746) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 114358604922892) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 819734300642705424) (lf 107759387836472) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 105014501302310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1126030764498567338) (lf 1044946177043005514) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 81367618945044) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 909808493555810324) (lf 1138821)) (node (lf 1237135) (lf 9297915697060171284496) (lf 14764834872) (lf 1237135)) (node (lf 6107521035) (lf 97862910623752) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 1098993770618060882) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3342709) (lf 14764343332) (lf 9597722763)) (node (lf 57728185999397) (lf 138546787188760) (lf 114362497728582) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 860285395295158292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 91266713174024) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 105564056289308) (lf 114360349818918) (lf 3422724115)) (node (lf 12685041813) (lf 954855485617012776) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 945847187588923430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 115462680231944) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107127819) (lf 119859855229018) (lf 115455969345584) (lf 6107127819)) (node (lf 16980123837) (lf 12885688392) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 1044940129527726140) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 9002893890470824935436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 936856484565254164) (lf 1409359877)) (node (lf 303139) (lf 927847086018904080) (lf 990902981312987196) (lf 303139)) (node (lf 182526178525196) (lf 14764466184) (lf 182526178525196) (lf 182526178525196)) (node (lf 132507124957392) (lf 666609712007053320) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 127550328602660) (lf 9887580933094851559428)) (node (lf 12550791339) (lf 783712101901647900) (lf 1098992671844630602) (lf 12550791339)) (node (lf 117112149942421) (lf 945837291984273428) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 127550328537096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46730922074131) (lf 92369916067880) (lf 7305793452179133595690) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 837765193034842158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 666609714423037964) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 954876383787122766) (lf 7748524321546269409330) (lf 18143888187405)) (node (lf 140750441922748) (lf 1135026965750710362) (lf 140750441922748) (lf 140750441922748)) (node (lf 66528037642281) (lf 1044942878508122180) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 990907376138338316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 909808495837659156) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 9298239956233342550032) (lf 990900782826569796) (lf 88858040197222780681601030)) (node (lf 8781650092566125265038) (lf 860278797688422412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 81367081844744) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 107212047974416) (lf 909835981346619428) (lf 5301985295)) (node (lf 61026184060971) (lf 1080949679992668188) (lf 14765654124) (lf 61026184060971)) (node (lf 14430134471) (lf 12818251812) (lf 14430134471) (lf 14430134471)) (node (lf 1153058410315284712) (lf 14764408840) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 954870335063883822) (lf 13959102512) (lf 1237015)) (node (lf 1531963) (lf 927837187193028654) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 860290894866645042) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 120955674591244) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682645) (lf 1080983770423492698) (lf 1098976173398786098) (lf 121506840682645)) (node (lf 125358554259650) (lf 963883576398102606) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117020816129425576) (lf 1044943972181205062) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359023) (lf 114359141695508) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 91263223513124) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 105564793585688) (lf 945863681135755332) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 945832893937762316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 3758391304) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26940249612297) (lf 13087801368) (lf 134154378182692) (lf 26940249612297)) (node (lf 1369121227842846736) (lf 8855256902879259574312) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 67626072629275) (lf 127556167467044) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 945863679390810120) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 1135014320695902262) (lf 1098986069003108400) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 981884780768084022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 122608700391480) (lf 7047258149) (lf 7047258149)) (node (lf 3457287) (lf 9002812825677532119052) (lf 3457287) (lf 3457287))) (node (node (lf 778273) (lf 79171279847440) (lf 120959567183928) (lf 778273)) (node (lf 118211393151111) (lf 134153237332063) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389533805) (lf 1098989372571549770) (lf 8389533805) (lf 8389533805)) (node (lf 3277113) (lf 909808493555744788) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1044916484390191124) (lf 1138823)) (node (lf 8191210140627507527822) (lf 783705504831881232) (lf 134148204101688) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 107764957872136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 14765514860) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3449251) (lf 882803388063301668) (lf 11476787339)) (node (lf 57727649128457) (lf 138546787385368) (lf 945864780647383110) (lf 57727649128457)) (node (lf 64327135158293) (lf 882810540257738772) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798679) (lf 120957687906312) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 891803992932794406) (lf 10134659219)) (node (lf 12617924756) (lf 1134999473396187176) (lf 12617924756) (lf 12617924756)) (node (lf 139103053717661) (lf 1098983323579875366) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 134154378182664) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 136352529645688) (lf 127550597431344) (lf 12550643867)) (node (lf 2072765) (lf 954876383585796174) (lf 2072765) (lf 2072765)) (node (lf 15638257831) (lf 909834889686761540) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 8560181039900245147660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 882786898073387028) (lf 2483134469)) (node (lf 1368227) (lf 1080969473349779472) (lf 120960239239228) (lf 1368227)) (node (lf 12322920488879339945998) (lf 127550328922120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 76969572139016) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 107212852977692) (lf 891816085010481188) (lf 86321394720901)) (node (lf 15772115115) (lf 819740898920677404) (lf 9002956974950468698186) (lf 15772115115)) (node (lf 14832803989) (lf 1044940126843371540) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515496) (lf 882803388063301640) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046451145187346) (lf 107213658783784) (lf 8560181056392919564330) (lf 10182981046451145187346)) (node (lf 135801968320663) (lf 105564793798702) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 107764957872176) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663))) (node (node (lf 10478020867438799962132) (lf 1117005970372755534) (lf 990902980641898546) (lf 10478020867438799962132)) (node (lf 565315) (lf 1117024661869101168) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 1098986074036666436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 120955675181068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79187223900077411688054791) (lf 3440993) (lf 1044949472692207636) (lf 79187223900077411688054791)) (node (lf 100617059377319) (lf 85766739034136) (lf 936859786321412164) (lf 100617059377319)) (node (lf 14027440272) (lf 801717705861644300) (lf 14027440272) (lf 14027440272)) (node (lf 16846315699) (lf 882786895388639240) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 1044943972181000228) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 6715398561528040243240) (lf 134154378182764) (lf 91277957943849737030778894)) (node (lf 14430036119) (lf 122608700391460) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 882808885621522440) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 7248216112) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 864793395250806838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 891817741525762098) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 7305658327697637818380) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386137229) (lf 136352529055840) (lf 120958896013368) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 1135023662652194900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 1098987168514957382) (lf 7315742795) (lf 7315742795)) (node (lf 3260721) (lf 1098959680723779604) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 1044926379994693668) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 100060390408216) (lf 1098999268511744068) (lf 22542605918217)) (node (lf 120410953392339) (lf 1044912086343999500) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114419) (lf 111055640756232) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035244966473436872712) (lf 117658683621400) (lf 14764834852) (lf 10035244966473436872712)) (node (lf 1466419) (lf 8043618178033072422952) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 134153237332004) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1098986069003108360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330320810210796666888) (lf 954870335869190202) (lf 108858899480624) (lf 10330320810210796666888)) (node (lf 173731159187514) (lf 981890284366020666) (lf 173731159187514) (lf 173731159187514)) (node (lf 7852564549) (lf 115461539381304) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 114358604988428) (lf 3260681) (lf 3260681))) (node (node (lf 516119) (lf 6198808649475800924176) (lf 120959835652152) (lf 516119)) (node (lf 1035945575395639430) (lf 105013292728328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 14765654111) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 81371108605972) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 7305757411287486660628) (lf 1204363)) (node (lf 6509830173) (lf 9150368766067990708240) (lf 7748515319844572790844) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 108858027065352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 134155183489119) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3219847) (lf 1098976173398310948) (lf 13624500363)) (node (lf 15570641062) (lf 864783497901178908) (lf 1098999268645961798) (lf 15570641062)) (node (lf 1531287650685190164) (lf 891794096455729172) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712130775) (lf 3758489608) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 990907377883168806) (lf 12013723795)) (node (lf 16376103060) (lf 9150666016837537234984) (lf 16376103060) (lf 16376103060)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 1098993765584617480) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 138551552901244) (lf 7305793456577180106802) (lf 12550627467)) (node (lf 516155) (lf 116561118232660) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 114362363404356) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 990902978091761676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 7748524305053594992660) (lf 4630814725)) (node (lf 1315106069458231330) (lf 1080943082922901520) (lf 8560235109484052758588) (lf 1315106069458231330)) (node (lf 114912858300559) (lf 134153237331976) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896979) (lf 114358604627976) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 136352529055779) (lf 891820483057057828) (lf 702640716170477700)) (node (lf 12617859212) (lf 954868684588482588) (lf 1044946171472969802) (lf 12617859212)) (node (lf 134705007206597) (lf 81371108990996) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 120958224842760) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312403) (lf 837765192095219747) (lf 120957688447018) (lf 10537312403)) (node (lf 1107989974220062870) (lf 105564793995310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942181) (lf 115461539381296) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 666609717912698892) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1080980471888609364) (lf 120960239157298) (lf 86322065875085)) (node (lf 1614019) (lf 117654187327560) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 909835982755938374) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 1098955282677858316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 945837292856688660) (lf 13355901063)) (node (lf 127005875314855) (lf 105564390883352) (lf 9002920942854914785348) (lf 127005875314855)) (node (lf 16107839632) (lf 882810539720867852) (lf 16107839632) (lf 16107839632)) (node (lf 68727597867123) (lf 945837291111350280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 945866977925742628) (lf 13892706439)) (node (lf 1071961176664260774) (lf 783718700582027304) (lf 1044950569519480914) (lf 1071961176664260774)) (node (lf 16711868629) (lf 111063492804644) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 945859281344233480) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 107214598111286) (lf 1044938474622779440) (lf 12282159251)) (node (lf 138001394393267) (lf 105565330866230) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 120959098306610) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 8560054939110678544396) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 1135043458626453624) (lf 114362363183160) (lf 6936696433977169445004)) (node (lf 43435608825863) (lf 1117012562409160794) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943787) (lf 945866978798223434) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 9002758786880050085908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3441009) (lf 120957687906340) (lf 1138699)) (node (lf 57727649128487) (lf 116561118134296) (lf 936859786455629894) (lf 57727649128487)) (node (lf 120410819158163) (lf 1098983321835044876) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582645) (lf 127550328438792) (lf 16980582645) (lf 16980582645))) (node (node (lf 87970662170764) (lf 131954482479128) (lf 134148204101668) (lf 87970662170764)) (node (lf 11289920815357025861650) (lf 927847087629516840) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139035) (lf 105014500917286) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025498824900668) (lf 108858899480584) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330428900450345582600) (lf 1080971125435793466) (lf 111057922768944) (lf 10330428900450345582600)) (node (lf 1548475) (lf 1135012671696896058) (lf 1548475) (lf 1548475)) (node (lf 15638241477) (lf 127550328922168) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 1098955282677432332) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 6420223621556246741008) (lf 115462680231992) (lf 1319063)) (node (lf 57729259986953) (lf 6375637000) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927727) (lf 13959528543) (lf 7449927727) (lf 7449927727)) (node (lf 3547567) (lf 7453286327881157722132) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe61e083f8a7970f149e553d18ac64f421c9c22907254cde1d49336a823010c26243d5808a0f52a07c179281b215c3c9c8970f251e9e3d381faa81700f41e55233827648cc1e5484590ba21123f3c8970fcd5026304862ca80f19bc1e588071119501608793d6a80708a41d854018f1622329ffc05927f609aa9fec59f0b2e1b3a1fcc0610b420fe29fdc0dd01b200a21e5c3b707954fe653e8b5b06822bf2245c3c509154fde1d580d526394fd60c381b6a7e7125c93553f18932125c93653ef8e9a4fb69ef821f10be06dc3d1c7ff0f454fae370836a8a77149429d53e98b2e173a9f3c6050c0615929f2c21f27c714943a685370d6e4f8642b8895912e22529efc525043e14da9eed3dd14be0d1457353dd868e0d0c53a53db817607929ecc421084e3e8a96ed06524ee125496e53d7876e00f409c92330795122e32c848a96c72d8c54253d58ea61c328c8d16f1ff212548c8448b824e122a9e9c3c30bca15929e8c557003a09b21b6c3a706d94f3e2ec80810a8e0aac43587cd8ffa1f325b1cb0906822d8a9e6c11d09194f2e296852f090d4f262cf859b0e814f1e157836a85fb08d417e53c585d62d0a9e1c3c5023a122a9e0c6e106d94d5e3a99356a77f0f14245487190e21de64288778a77b0f042ca83f4a77708dc2cb8268a773031c16a436f874e0dba9dbc3a70dc20dba081c2270176040a171c3ab05c54ed61d2822907594ece2b685b8a7630b7c306c6110c1a15929d7c23301020ab27cfcf9f1f1610847db53ad880215b41e553ab8e8e1bea9d4c42324e9201e4288806a74f044401d8497266220d699481388f1721443c542438af208bc41a882f10fa22743db888904864e961a3866ea46720243c6c7fd0f19219678c8f2509263bc23e7cf19092e3c923e4c5530aaa1bb23c1c5a124651a563aa870e82b308943a785250bf60e8c063834f10a6216445788830f4a1f3c456878311020b4c16a80f501ee188c31282a70b160134040802d0bb215a415687cb0f922144448876910ca1f04005854704aa056434a81fb0e4a0604368836e85a717ec1d182eb018e0b4a1c9c39327471d541d845398a4a1d3c29c53a184560ec2389c0bb016a1c4c02c8028a73f15c4018933aa73b15d42ec823301024cfc15587c50f614e6e9c087510e811f6e04682aa820f22743ed4101820e0804080539985d228529cbd3970af215d493e5397a19615c48665395a72a499c2bb92d6a72b15c42b99268a727049c247432f87420cba9c8c77310050c2e01492f906160cf29c7c09508314e360cc819508314e2e29792fb0052064c10b5389915e1f3a9c3c5250a724e160da938390aa1e76452879ca7031b7436d8564a6ff0354082537da116440c13b8ea8a6f7177430a426b846e09aa9bcc095083548ce11b9232a2f74624210917a87670e943ac83b2a6d74ab4933936b24ad4ab6956842308423eaa956d2ad084e3e6a9bbc5e10836105c01086e30ac94dd677693739e2a10847815371874a0eca9b7c6df0a2a1c3a9b6c18909e54dae21284211f0d4da62fd82e90c49113629880e108994d9e04a841ca6cb1b8c23e850aa6c73bb478a84271c7d4d863a887410db617842b2535f9f4e4b3c213926290b7217442d535d845604129adc041261600a29acc3a70dd24d5e301874087a701141e941e7845603fa0f2c1e503fa079a9aac499021e04ea9a9c56f04854d462c7805507d54d3e13b934d84824d2e03b93498f661dce44f8772a68f18243185345845e1ec41215343851609029a0c54f0a920fd299fc22f006e091299ec1a702754cee117824490ef224443b53398dee19c299bc6ab02ce0cf299ac61708b14cce24b811102754cc62bc8244a65f087c996c1fb0a6e1e944578852a65704ec994c7b70f1321f43c446c18d821b1c3a0532782ae1a44992c17d0d7a4c8e3cb885d11314c863038630a63f08040ff82e30e6e0cfa98ec60905c54c6e1d081550d260cc435e93198fca22bc44953178b964c5636286cd0e8118d61e193148c5f18bc3958634a62b179404f841aa617046408b8216903703ac018802f1f82206c985444d8c261132170c3ab05c14bb6298861308a11c4e0df81cb016a085c08b92ec8e231c443938712a5db08dc05f8029037e072c97653138a621132988c7c310272144409481b80564c32405c89d10351d863b0880aa61f202c44e886c9047220c41143d5877e0f523e2c89d0f891d9e3b3883490df16241f447638ec621ba3efc7670fbd20363b1880ca61b0efc25d83d08f7f1efc44f87dca61700cc018908487ab16041ea44c5877e15fc1e943d5898a0f5216ec3ab05b94c263a586b8a60f12ec982c3bf07a93d467a2857f1ea11ef644e87bca6070efc1e9530181f24bfe42c92fd91061e0a97dc16102ca00a297cc16302be00a21d8c3a507614bde36f81990a1548ce030826c8edb1fc445788a08ed717ec3a78527018e089429c885310b21db43b588470f06220427980f5084a188a912c195033210728fdc72d0e560f041e18450a3bb48948fd842723b94896212842323cd486e1e183bf244a48cc213921aa44b10942119224a5eb080410481e2848308bc12052f38e5e1c9c0cb836ca5e3265446682eb12954bbe02c92ed80ba085a1ebc04307ad4bae97592ed005a00c479652eda5d6392c01b8e2ea5d700bc01a803b1c61) (ReplayFast.packedGroup 6 0x52eea0d853aa973082408254ab843e04cca5593dea96f1e740dc54b58332085aa45d17b22c950c6a188436a91304cc0da484990922152a38d47107954ede3a99346a743522c15783b103fa0804a44538b8e6651523efc75b27411d9615793b6816f02dc9c5415382a6054417e87df0ec952161538195830e52120c9c193032a00a2a42c373290952ce0aa817ca74708ac9d147a9a5fa1ea2a58c247067d209e4248826a95f16c403893aca95b065c9db54aba81a05faa54c42322d9529e3518740a94b1024a51c601086d194e3298740a94308a4a4fc75b076152762dc949b8ec61ecaa4cc63d0f5d525e2f182baa92b1ec499d5431a86203d2a49c857102e100aa48c21d291f4ddca2ec37328b9523697e88590a69522e15787270e560dbc1049454914b216444092fd10a64e2417680c70bf64da4452828501ed05661758158a9135154399836ea90f061ca42c6d706b1520e40c8858a9032104266547f80de03daa3ec22500de51ee29d940d02f951e602183d0a8ef061ca3ac1b90f3a215429a5473848251c63dd8808a8df4bfc29d546d8db21024279546b81720402a34d2f9067d519e0678438a8cb1bac2875463826605e2a30c0b9016600a2a2fc50f0a1a11dc291545d830e087c42a879d015606e2a1ec5f92879516e02080bea8b3034c082545781aa515615782e0a88b17bc3a381890daa102437e944509e5514e37e88ab8f4622aaa28c1910db20d62a27c2a7058551362cb826aa897066428654498b420fdaa23c6d509e551163fe88a88c4750d4311544383461bac2864627826606da310c6270e2e1882a20c0d505c150fe06a942ca87b032421b543b8afa173aa1cc1b9270614eaa1bc6df0a1950d6442853aa867062436a846309e1221642d8884a86320943bf542f81aa0abca16c60905c150ae30982e0a85316542e75427854e509605182c2a84715fc1e753ad81ee4eb431254218ece2012a0fc6d509e1507629d86fd283721f442a5419a5fe03daa03c28521214ffe40387aaa79f218c42953c784524dc29dcc00b0f554c069809414a76307ec43353ad8f0a221a9d4c607089d4e9e2bb9406a7331b544485387a10a15dc84a53778e9214ea9b6c4931fd54d8672584971d054d5e3fb874910b614ea9aac60905bd05661d381588e27010438953538aee4d129a7c3c326c14d0e11993ce86170ea4185532f8a4a4cba998c3ab27614c7e10f9386a63700c49a74b63846e4ffa29bc74d0a6d22d62bc933891670d1498d48b1884a4ea2457c033275922b636e9356914b0e8c9dc48a387564f1a44fd3dd16c522761769398912f08bc9d347db8bb61f6a448c52726d9222e101931e90df0ee4437488380764cc242ec22f26a521461e19376909b00f49aa47ff8ade4d0a17dc23505f508f6117823c855b08cc15642ab84660aaa208c3bb08210f961dc83e487d70ee41f5433187420cc212ac23104a90946118825084a708c4129424f8462093a16ac3a305a90cb61d0832c86570e8419542d787460b5a11fc22f047d0bfe11a82fe88e30ef423843e787720f9a1f4c3b907d10fb61dc83ec88db0ef42364475877a11d2237c3bd08dd13ce29384f2886f14ac21b47a58ffe1e923f5c7ff0fd51e663ff87988f0b1ffc3c241fb90ba07ea3d0c85d0f411ff642e884c8f2f21743cb47d98ffa1f623ddc7fd0f751dee3fe877a8fc71ff43f1400b90a2002a3bec8510ef920de428883680af220c02b488191062202415c883105520664418818907b225c41e4841912e210240bc897102d21f645288a2909322944244821914a20823f9c8a50fe5218e45788628ed322bc3b44847915e211a41fc8af107d209645788248fe322bc3f847e5915e1f92435c87d11151fee43e87fa8fdf21f43f7481d912220723eac8910fa91fb644f87ec8fa7227c3e947af913a1eba3afc89d0ebd20be44e882e8e4b22cc392486991621c92433c8b50e49218e45687248a8f219c2a3486190c6151a3d7c8610a8d1eb643585468f5721a42a341fb8f5a07ea3d4c7ab03f51e963d781fa8edf1ea40fd47698f4a07ea02bc76f00ad002e3b4800a8ecb1d94005475f8ebe002a122c22f0ae20912a0bc04509824c121adc39f06b50d5e1cf835686b30e7c1ac44f18a4e13c2265c5290995133629484cc886b14ac21a44398a5610e2239c3bd08e514ce29285328a6b149429a53eb874e4faa1ebc3bf07ad4f4e11c93d2a7830e9c9e053cd878a4f32a0ac2250a714e361e1938ca71f0f0c9c753938cb24e4a9b3c3c326cd4cfe2ba933ea6f30f0c9bc535187724d421e9c3bf07a54d962969364a63b0eac98e541380864c0a983c57f260d4bde28a92f6a61b011498642df87560b7a172c3ab05c9114629884508a0f14b428343d1877e0f421e7c3bf079d107e1e1841e88330f0c20c44178786105a225c531089511262988448889f14c4227433b87520cea19fc3a9067d121e1e2848686d70e9c1b54369874e0da2136c23704d909a611b826884df08dc137448f878a123a244c3c50911099e11b826687ef0f041fb44dd8a5e137219cc3a906710cf61d4833c861b08ec18642bb84720aea1fac3c107e90fc61e083f087e70f041f9441b8786106a20ec3c3083912361e2848c875f0e941d743ad874a0eb2287c52d0a1d142e296850a8a1314b4284450d8a5a1432912c3c32449)) (q (ReplayFast.packedGroup 6 0x13c046885d2ac7002c3dc55558e6a082c25184b30a15345e1d483ab1a2b1684030826e9a2700ec0ba95629a230ea41d584170832154c00b826e9a1b005c05f4d0b8f764cea683c04509820f42682c6ef0cd6340e35684ea9a0319fc2754cff887618d267ec58907c933160ec814c989f13d49b34c038b020f3a5f3c49109d5262625a85228fd31604ab444bf8f6e21ac3354325964a0d1453740cb9a0633140658d13051e1cfc39783a5064a33fc25f862d160d12fe30e8d14864b0a74065ccc5019615d468a42f9897e0f3a065ccc5064a00ec99d87b90f6e1fec6018d170afa0be406595550fd20de41cb8d048fd312440d387e91a0a06c46278d1107ae34546838421092a342c68684f50a351fa63848d1081971e2cab28cc5007608bc5f383a7073a0ea41d583a5027204ec10d87e9174a2dd459c8b5d131219fc0c381551746032c19847e98f16331401d9565027604e410d822f17ce0e9c1ce83a907560e943418687177626745bf8b65168a0cc40c3815501971fa40fd80cd0196002a17ccc031a2e3314192803b26761ee43c595650dde555409d8cfd05f212d468842f9874e0ea41d28b7516ba0dcc17c8d0506223402aaac3251806555468b556f8d9655ae3268688aaab12442be86cb0d12193468684952aa933f66018d17198a0c9401d933b0f721e2c3d881072aca0e9409c813b1a2233f462781b11a0a0c446818d0105fa0d1436584b5174533f625a80a304362f9c1d3839d07520eac1d28b7516722d741b9818702aa34140dc82bd0f3633f467f82cd0ed155a625f83d6aacb04440878d0d0d663402a0bc63d00764cec3d88107021e0bf43db886b092e225c338866f19131d144594c038cba3314192812b1a060c6c3598d0d112e05d460146b3874e0ea41aac1270cb20c321a9c57f07ad0c966628be7074e0e741d483ab074a3224ab28371062a0c3c6818d171a0215e431e8d152ad20e5c1ca9417189e0af467f8cfd050e08fc3db886b2ad626745bf8b65168a2b24335835306aa0c94359879b037555ae6628c892aca0c5468b85791a06505c6278cff050e08fc3da87d500820e5468a85ef05ea039405f80951a161084ab754179912505c68a46b38af208bc359834310c608fc2ff9516a60f01149835565aaca34041d383a902360c3431b8cc50626345c2bc8d031a0a1cd439783a51a2a1c3437b8b652ad61edc435866b068a2a1aab5ccc51a2e15e4ab5823eaad31764ab48cfcaaef21dc2f855659a2a0bdc1d383ab06320b1c16080930576179468584212ac955d627a8520a82f109c6888d070afe505aab9c34516c155c62298104aadf504468353a58c7a043cab782fd0fc2041c3c58889274a04e2ab7c341068655b609c94010cdd55ae6828d031a2e1cd439783a9074a345438686f716ca0d045435417884e505c6835569874e0eac2ea85d70576027c68555678bca0aeaab2c3d51a0d5546aa88240aac704e4994885caac30ffc2c4804f07d5557e01d813926520902aaec3fb0b124eca9e1c4cf2785556e26795598b2a0fdaaabc647022a11c2aaac3cf1a0d554e99d95518cde553e43587b6aa9b18f4337554b8c9a4f329d4c453275155261cf86d710c5551e11c823705bd121624284dcaa8b1d5c2e4862c8ca7195c32955438dae1bf2aa0c3090252193418d54cb80524feca65553f807608f23b5c2eb0ed554f6055821d037154ee2c09412aa730b8417182b304b61592a51c0cf294554de3b38546aa6b1ca439b862caa671a440ab84cca9bb089406494dd0a7554c6018828d0af254be03c952da6920902a95c1a30dd6142aa6cc74929b154a606880d30051549e0538185037154960c386d706ad548e20492a8aa43089429d551f84560ecaa8ec1570d22132aa8dc373290e0cc43f387f4aa33086ca2955178f761eb28bad17507fa45aaa8ac2f70cba0c72a89d1971e4e0a2487d5091851a4242a0dd41b0dfd514e1b99452a15f544ca8a90af05124552a8ac2970522420aa89ce9f1da20a2c737551187161f7aa87c2232a0d542642b8859112a2204a8486bcaa1b17bca85c6d72839542638f861eaa0f14ec19887eb8fd6217aa82d2f900520c0c19e535b812608e49ad5503845654125b8c21f031250e254bcbe3152e2dc4a818bc6a9e30d14a784331868a05543498330aa0b0e2c1d655038b5a22caa80c5ad164553fe0b384dca9fb088c0be54fb8d221ae2a78c15529e13e7e1c582c691633e7c458925b084e4aeaa7cc1250242085aa7bc47709d153d62288454a9e705240ef54f18e9a53be111947aa7470e3c9d154ed8e4e18c2a59c06f296552b630980e1089d174e1c494ac8ba317442a485d2a9d302aca7454eb819253a610e937729cf4bfc07a4765832e1d92a72c0dd04c20b8a3d4c7a901e9538ea3780f6a65b14940ab932ca9a7184ca6954e180de05f2a6fc21f26ed1e5e0be87970fd15346a6881b6a9bb10dca6dc82b10b1536629d941b0df550763a4941ca9af4fec17154d5878a0f0c28454d381c20b8aa40d4811051530e9b887290e56530aa68c7a10fed514e0c386d728a606e2a67c7930edd4ee6026858b27715336176806d2831532e15882e0a9930e7c3f8876906ae053ca63c2f7067953163b18860a987095c171820f067d4e861be93a0a9830abca15c0e128551f2e00587caa97f091ca5ec5a50545) (q (ReplayFast.packedGroup 6 0xa44133826928e6005c2a985d90576301a6abc4591a2e355c6e68cef1ac600fc3598e251c0e09c424982410f72201c1e583fd1869355e1db8d171ab233646ab8dd1045e00fc3598e251b8609c431d849304821ec43dc87b7100e21ac45786711b7a4ffe2f587ae9ab30fecac686b31c4a09c46ac8cf31c1600fc2499353a8e209026acce2504e21acc1fd8589076e0e9c1d483ab0cc2339431d84931ab209bc2a98555061a007c08d82bb1906331c01e82330bb24ffc1e54d5987f60edc1d383a90756012400b8019061a2ff42ad88af0576200466382331ab138961d383a90756099c13480192afd198601f822f07f616241db824126a61ee43d988070ec60f2caae85b70cc219062f487ae88b3345c1d383a90756116471295892b1a190400c830d0aaa193c1348db71baa30fc67b8e2904e200ccac34641ab1a0ea41d5826704de09c42c2864119a636cc11f95918f661d8c2db958f8c3a34da60ec04f02ea01e2320c3a707520eac1378555061a046c13382710d66345cac7864119b2370c60e8c9cab1f33cc7058cbd183b00fc42e849528e119061d383a9075609bc2aa830d0236007c2c2855304ce09c4359864119ca320c24a803d0796200c3b185b70c3a3322320c3b7045e00fc42e87b10f721ecc3208761100e1d8c21083cb0b6e30842f4841b183a1ebc218846507c9563668b8d511aae332c6b2803f181a0a44ac35589874e0ea41d595891b6e3544327830d0622007c00c826f0aa6562e15d82c0ab13345c1fd84011aae37546e8842106223084ac2d51d058138961d383a91b5e33bc7128d63007e1acc327830d0626381c0848cb71afa125499d8e218f721e2c09c81751869116622c8daf17df2fbc61a4c7581260aea5f7cd171b9a0ff40278cef007e38841d483ab1a8a0a2412087b10f721d843bc807701ca03b42108c751c26379c04a951d17de09bc00680bf1b3b07741604bef8aa616149bc843107d1116622c8bef182e30e42108c212a3a36742ec8c069b3b108461094730c6e191c1d483ab183a09c41338269002e154c614841d09ea30c260ec03f1a2e0ea41d58c1d18520fec12087b9100e0f2c2138491186236745f85473884200fc1db8dbd046a21843d6880d0f7651cc138885ca8e7345c1d483ab04ce09a402480170aa63074610841b07f610c44374dbd9a2e162460e4bef88b22ff25f6c42119bd116611a8d17074e0ea41d5845904e20a44133826919a6336467b8cf30092005c2a985550b0a0edc20082bb198e17642108cdf083610c4437880d28e6218222ccd1717de11646c88cd91ba216ee2dd84211b7916ee200803f1a2e09043dc87b50f66201c43b8763079637242dd861d1a7516ee2488d172a3a348c2ec82110e7616ec2f886ad0dde139428c84f509b9116622c8cd319e6108466f8589077208d4a8e8cc70bb22fb43d5863728e7191c67283a90756109c6758c490956367627a8095091a107400c855304dd2fb6a8e8cc70bb200cc2c483ff009e0ee411a8813100e21bc1f583cb086213242488d1119d613d467284e50c8e1ab43d7886d2ab919060198427084250c222cc58907fe013c1dc8d170e7e084c1ce803128e62fb46d9885d0c821ee43d98d1f0ef21d8ca8e80770b6e1144072861708b23672422c031108951ce01883b92b0a51cc4575587884e108442e94318b120ffc02787b10f721ecc3b087790ec621bc03c80770b6e0884064861d0c3250c2ac2c491006216241ff804f2ace1d841f584c910ba1ecc3b185b92af71ab4272556780621ec442e551d874e0eaca8bc5e5013e0aeaa0bc61d0b6d2fbe1d3839d075636dc6ea8bef19ee38a41db803f080219046978427084231fc6f780952acd211640487bb10b919062c4804f046a176412087b10f721ecc3b087af0ef21d8c43783eb0c8e191432080790b6e16e42fc951d0e9621144334d67806221726acc58907725622692c0cb1a2e34942b3857f0b020eac1d4854904d209c413783a70a96005c15d854d00320c34ac28049001a0f44a0b8d671ab1505e6778e251ac6128c25d8e07282e32da6b3c3a707560aec6b384b31a51359eabd823307fe16241dc80312b0e359c71484a30bb2383c12086472a2d561e11985890772561c42e87b12b131d843d7886f0bb61764218841b1bd5561e31e863b09463572ac2cc3f1872307461a8bfd180e30342ec83b90b1208bc31e87af0f6208faa62d4c50b71560e2a9841aab030c5c3848688aaff15541864d2581960f3c6929302aafb0444ab2c63b08e155563b38810a93b15bca4e885c8ed7064436c876aa66b4d2403c4d259a2e0e9c1d483ab001a003c008802b008a010c133826f04e2154c2aa85850b2e0c34ab28d251ab312cc6e44d259a4a32dc6548bf7190615bc1ff804f04821ec43dc87b30ec21de43b183e900ee16dc21880e52669349669284b3186134961d383a9061a0eac15d9555083a3494041957b1ab20ffc2598e129ab308bc02783b9074e0ea41868d590ec21d7c1f58111021e13242478d5caaf712cc67555798f621ee43af878b014e04eaab2c3a707560aec63a8c6317e23124ab283ff009e106c42e84310f621d84437556988e6558e41b87b89ab31ec4a9f4d25994636f46928c2119be35641dc82330102013c08795632a7d559663a8c4518c631546338bf1189231441dc8235021e) (ReplayFast.packedGroup 6 0x9e442e87b9100e0edc3598d3b28e65474ac48495115e3082ac4cddd0842382aa39c3b70d66349c24a8c07915e301a69dc03f019609e442e86b31a7635dc614804d0802211269dc7b9100e0edc2d28495115e032c12383ab074a0a7460482cb15b534966d9958f019609e42d282470e7e1cbc1d2862d053a2c1a68bc2cb1a6d1e063d987630f721de403b80790b6e16e417580c7044205541a2869301ea0cbc3f3878098a30ffc691477780ee21c42db477598a2547463344598b1216da1bac2eb14dd084632693be8197032c69284590cc208443bb83750eea00fc0198bfc8eeb0ea41d5859704de005c0068d171a7633645fe8cf707fa51cc3ba80e5017e0764675477587520eac9dd859704de2ff468b8cd907fa012413880770eea1f541d483ab277615f4664859704e256a2a39cbfd0426080c1d280ff2b3a28b269dc57b07520eac9dd82711a2e09043dc880728e634ec6048d4907fa5622a39c57b07520eac9dd827104821ed43ea87b9100e1de41d483ab0b2e09bc00b8049001a4eec1388d172b4a56c4ac9947300f20764aca4c21aa3a30842108c38ab4b5694ad8cc3f2b5f12f4ac355ad83b20b1aad2c3a90756165c1378019009200349dd82711a2e56946ea83fd00ee0f2c076849118fe56ae0a681d91c3956961d483ab0b2e4eec138857d2b4a01bcad4c6cb0b96569e30b82f4ab4b0ea41d286cb2b432d6c1a28b92ab371b2c34443758eee08441d483ab0b2e09bc00c8017001a4eec13883a719a6305c6db80310afa0c4c6a8823d0f6e1fec25e86cb029a069c18a8d8706ea0de41a886ef1a3e1a246e4c55b05751dde108866107520eac2cb826f0032005c024800d277609c43bb8cd3182e34dc6e495918aea36ca3b9c7730f6608f2ac6c6cb0b9537266698c9702ea00c412087b90f161de403a80e501da317c05f81a7072a04d418b8c0d822256423bbc3a907564eec2cb826f0032005c024800d04e2345c3bb857b007e30345fb8c9d19860ff4ac64c0d807e15ec12087b90f161de46e4959b027204f40878111034e5644a398c0cab3705d461f86cb1862560625a84ea9b93124424a95911b9205d4ac08c30ab230e9c1d486b3061a193c7074dc9807e15ec12087b90ef2372424a84912b02564ca3981dd062d5606614956f862e0c6c2be87092add51ceac9807501ca02fa6e4cdc918620ff4691477787520eac9dd82711a2e33645fe8c8319ee0ff401981750afa348c3bb87891b8604e4248849519d6339436586b30c9a56026e1c10f0222332c3598ce4842319841d483ab0b2e09bc00b8049001a4eec1388d171b8651cc2bb821119b22ff464183fd006605d424c8d2327234e441e542118aee197401f82410f721edc403886b2b2208440ba8c9d07fa0f2c249959b195908462bb82110e762fdc24c95a109ba30a4274863b2b471ab433755a18cba566e359831aab2315dc01f82410f721de43c5959101ca01d45fb84990272043c0888c0d0d6630a2ac8c577007e09043dc87790f16566c5fb8499027a5644acfc1a7017d566e03c959307fa02fc64e81a7093204f2a39ccd3182e34dc64b8579006205d412087b90f161de403a80e501da317c05f81a7112e04d46d0810f0d6635426e1c65d07520eac2cb826f0032003468b82110e76370c6d384b709c651cc26e4dc38cba0ea41d5859704de0064024800d277609c468b85771b86566c248849319d630c46a18dc91c0600fc1fe86b304821ee43bc814d00ee0c6407681d718e1566e2bb8c31006656541e588090f76566aaceccc901da3122acdc24119d556561fe8dc89b870ea41d5859704de0064024800d277609c468b8dc32b2a0764accc4b70299565e0199596ab2b15dcaca8cd919922ff4624803307fa03b4acbc3cb272201daacac213040603fc2bb83a5007e09043dc8779100e0f2cac8959300de12dc518559197e2109c61c4dc38aee197424884932b2205340ed9597007e09043dc87791b8656546144dc386321acc6368d3f1b8603b41fe8076ab27564c03c559799ca56563598318ab2701d41fe8d3b01da318aac8c491198919861d483ab0b2e09bc00b8049001a4eec1388d17199e35ac6088d710af600fc1fe82410f721de440380770cc20f2c07280bf2b22360c24c8c9103b235eaac8c3a907564eec6088d171ae20ff4667803f0af609c4ac6d58d0f720902ac6c8072b130f2c24895878d9613aaabfc0a70ebd19866b88d3318b2013c33055678ef2348a22ccd2508b25576aae856f0ada334aaaecdaf0af633ba22ccd2508b2032a421c82b108551ce359831903b60532439c8730f7608faa02c3a707524c8e08d830c9c4b055ca7d8dd1a64605e26e6c2eb167136f626484e69b230c5467b4d5989ea121a6abc4992809344601f8d110481348e027807897df30fc35a8c10908b00ec0ba828d2a5d1986076807688b3345c22c8d911b5e334c6d98589182e0ffc14880312b2209022ddd49b0b69116622c8d171aae18f45f7866119b2374442282910b75211668b8dd1084251cc61085d92a3a348a330cbef0cc233cc4228c389a231ecc3b1955c908b00fc1fd85890c7a08d41db804f0522559c42287610f5e0f2c1f484930862102c70b8e0b1bd613d4688466197de0fec330865d0e7e1cbc39d862d1992333c367861d0d6a2f22330c63d074e0ea41d5866104e2)))) (q (q (ReplayFast.packedGroup 6 0x5cc18b47d790d621e23c0c2ff0fc61eb231cc17319a6333c62486390f021f5c67284950926364464147d78f02124466580cb0646091c1d483ab10f633acab78cef057a1f5a43dc4910082075c3eec11d02991e0643d84911996032c19183a707520e94668831706321f74672811d0c9a12345f48781198d2fa6020873504165474662850c8fbb032c1918647022a0bf43ee87ed199209ec1a5487b8d5a332c0658323074e0ea41d2887b16ae2fa45b2866719ee0c54668837319d6076455a4be999e6332c1cb8cd106a22fa46634bed8a96156c3444be9aa3a2fb243dc4911906125424c8ce519ee33ac43d8709062d21ee3268ccb01960c8c12383a907561a24ab7854b19de56243ebc283198e332414e82cb15ad1e061a88b568c73332c065832307520e945ae8639190612dc67546399996032c1918247075233245fe829b04f6151e0ba8a5a873b09442a182fc82e71acc0b98cd319ca0e7467b83130622320c66884950a8e331c31c8cc901960e9c1d583a505962cb459c8aad06e61a1c5a246398a8e331c101820b03c2032c1d583a519920b2c25a8b38873b05cc669839d198e151ea8e8780873b05cc67981730d66339431d839d1892334c249887b280a320c1d383a9061a0044084801f0032151c338866f007a032c99c8cd119d6077466780bf199209ec07282cb0fae1e2409d8139043618e23ebc7d718511e0666f842119e5151e249863b076e032c118888910d61f14417847108e61324276854726ce337c3c087da8a8f032c11885d50aa6151c1fb858f19b121ee679855b2b12331c3598ce5092618ec06585d910f600246e18c83061e334437b867111121f143c082aa90f7156cac48cc70bb215342aa86b319ca124c31d8bf719060c3c66886f717d221ea5fbc55b2b12331c06582470756333c664827b05962ff414d817514b121ee1db80cb046221ec44687ab0be219a42c586170d5a172c6774be9906e11cc276842126ce337a3c0c2cb1991193e3de8252873b05cc669857319e505ce0b9857b2b2105ce35980cb0f022fdc6c3803f02e60e746368c450222125462c827504821ee43c5813902ea2fc21cec39d0c9e2fa25f7c2731a892fa63598e07092a044401f80cb1afa09d471082408c9f2fbc3568be928e61acc61a8c0d007e0e9c1d482410f721e2c09c813b034e3084186864f187e05d46c14be9807e1acc1d383a909322fa412087b90f6e1e2c435866f0c6e0c34084933d18412fa601f80cb046209cc13a8be9110532b601f9473048130d624a86cb1c1d2fbe3598bef0922125424c8e0f1c0615f432786890e12382c21095851bb92fbe61a865d17de32561ca831e97df032c12383a707522fba61ad473007e032c12383a70752303412087b90f1604ec0d38bef98420c342aa854d17dd3086008801f017d0e7665b8c91073a0c7c0658275007e09043db87fb074e0ea4327830d0022007c3658c950afa02fc101820b034e07841bc84b50dde1a221cec6b30622032c13a8cad007e330c249863b04821edc3da886b0faa19c464680cb04ea032c15e8c8b197a0b2c2f782f0849f001412741739b0e2fdc1ce8173184130a62f782f29843032c13a80e5007e09043da87d5191a34ec645951d1946108465e417381960e7413a80e51b0e00fc3c082410f721edc3c5877910d6563c0b980cb007e039413a82410f721de4ac78c20981b04246064c218196091c1d483a5186a30fc3658d2482e71acc1d383a9074a126461481110c764ccc09c866f0ce205cc1a2863906e62d5a31cc2f7074e0ea41d2834516ae061c0dc879b0fe20d5ca9286390ce12fae26486ad09d10e766c38bf70f02308407286b3192200fc06582471afa2fac6bb8c11092a0e7402695971b060ff42be8d710d9616545f7439d873a0902610cc2101952fa669f8be90739361e5fb87811b5e317c64b95931b0d56561398d36873b18ec24b8111077a032c118839d0f621ee43db882f0f1621ac2388473266604e433786710d22055c36a818904361d1435e9327113201343fe81fb0ebe021c279559381ca00ec0658d6b04ea09043dc8779182e563e026817500e9361e01d86b31b42044406583a7075234dc13982410f721edc3c5886b0ff6563c68f82bd012656246c38db30a96156c1868011267236dcac986ef017e069c09d84912b35564eacf8378a673125c31d9338ab1f032c69b827300761acc6d082410f6e21ac3dc878b0f6220bc08882a72b1e125c31d93330ce211cc0d386ef09da147c6d3558f9b6e316e18882c097ef1e04a02855b061e2fdc62d8c5e9a770b2c1774c5bab120b025fbc0cb007e2fdc44787bb1a7609025fbc30f280a18dc18986b317ee31b463f8c5b092622d463c5589874e0eac63a4bf78082501431b811b06261acc5fb95890922563c2498cc51c05563eac48491008256aaac4d4730196091c337829b074a387425b8b00a8e7032c69dc275184309dc6084bf78d5a50142a6855517ee3082692c29b113d3086065824707520e946be82a127b92fde065824717df0a6c2e747818d660bdc06582790b16349401f8bf70626501431b885d0f621edc3de886b17de013420082550f02094a5f7cc29187e2fbc249866e97ef349401f80cb04f2308442e8c910f661d8c5fb80cb0b16169412383a9074a100415093dd27653086692803f0196) (ReplayFast.packedGroup 6 0x52d243dc6b520312186682906a8cd3169c3db87fb0f62202c831822f0c76020c1de87af0b1241141fa8431082213b428c851b0dde069c63683792051169e1488d6687cb159c2a483bd1e7e3cb47a0822f052218ec43087b10f6e1ed479d886b10ee0f9479a85890f5e175ca1843e587ea0fdc26483e51e6e10ec79c43e5886220bc405863b045e0ef42eb87af07ca13b4208800908e90f9628c86ef0be2169c33543e18a96159c2a4802b001e00341de887b07c20f943348f3f1e5a3d04117863b10c21ec43db8761105e21ac45a8f3113463cdc2eb87af0b123cd41fb84c908da13b46368f3a9347107420d84ed086211b41f484c907ee3cd2430c29110b919a62a585670a920ef4334906b1faa18ec117829110c241149a285890ec21ebc1f4840b0862106c827486187ee1324148863b10ba1ec43db882f10d611b427690630a321bbc33846698a96159c2a48b291fae3f3c3348fcb073a10947e646698c760ef42c483ff134610947e6841d083613b421883e910222034435876710c211b42f584c92af619a2594c29104821ec43b08b2920b61094828841b087610c41f4904696530a4412087b30ec61ec411783bd0c762ca42128c590c760a4412087b710d622d43d8882f204240ec1fb84c908da13b48258c6d8a320e6428d4b298c760a4412087b710d61ec4417841d09da2ca42364c6381da3fb262cc58907fe1ebc2f485b687cb159c7328e4b1cce38bc31d933f0f6e21ac33786b51ca50f861f283e098ab109473b43e58ace0f921f4c58907fe013c1f44b0f8cde1ab45874c49a67206c4446878b26652c3e31d81111b7a11c21f2c63b02220f9441788891a0619ba1f0c3e1161e39225fbc58907fe16e2587c1111eaa0a446898f7e87c304442b3802b077a0f8487f8f2b052243fc1178b0f1e550f96603847087c31524015800f001a2fdc1f083e4988b109478643e182223a0c99f87b90f1604ec79281b11dce069c3d8882f045e0ef4abc83970a4213b423784c907c20fdc78043e58222152c2128f0d1e2e107420d839d09da10c47808589180e0f94aaa846e97ef04442a58567001e2fdc877842521ce107420d839d09da10c486d858907fe013c1f488110ece301c2374bf7822200ac1de822f05222c3e12087b90f1604e4abc8069054a2c3a43dc56710f62fdc97490fd1f7a3ca4088802b267e1ee43c58139186b05d490a4bf78056159c5fb4c29845e20e4606c7bb11052fde5fb863b0222301c2388839105e1e3444493330ce2069c377852321e9301e26484e297ef18ec088822f11061ec43db882f10d611c4594cb290cdd21ee83390691fa63cf431d933f0f6e21ac337887b16531ab46de487b8c764cfc3d887b7105e21ac236867109da1bbc28c90608fc720d499f47c18e621ca4342c6850e191efe35594fe873b152c2a4843b07ea0ca600b841a856b0ad40cf836885f7094c17987d50f810aa6139824084a313d49e6424f8c7205cc12882a9049e0c7417d84b51b190bee01f857b26761ee43c587b10f761efc17d84b519610bee3438107076e12441d583a5021e04ec25a84a51c06191c17f82fd06a20dcc69482491689093e15482510c7205cc18d857b007e0bec15e8329191e093c6454329873a0ca43dfc4b51abd0e762bd8cac8653043c06587b1020e0e74191832905f90e7625a8d7a8653191c25284b51c050bee0658c55188a3164087832304ea09043d8810705fa191c2528c6c8553094431c81730196354464b82fb01965654087803b0eea36dc11e810f0f62041c17e86471b4212ac6d342518c7205cc06587e30552354462f8c97057a00ec0878d1f06520e7468b82508eeb15e431e824105fa14f608387b0873b56540654251873a1ec4120853f0a7a0bf43df8250873b1ef4083839c865305cc6a880cb05f70c8c6b542a98fc618e40b98329188a05cc62a87750552316406583a9074a0c8c5ae42a9821e15ec01f8495093231b46388c7f0c9a3164065832304ea09043d887bd020e202c17e82fb0a8a150c12882550552012402a8c63099e0fcc243843109da13d42088c668653032c123873f0e5e0eac15e832910f6323c68d84951aba357c6a6956f1aca34c413a8d630c5a2fda43dc32910f62ca412784950932301c70e8e131c0615f432686cb072e1a22603c87b0af600fca3982410f62041c18d84950196091c1d483ab0e12301c1658c0d1afa0a741918ad6981b126424a810f019615f4ab78c351aee1a24191863705f9301e6a2956f1a7d093e2bd803f01964cec6488cbd191a1ec419182750bb20b2c3e287bd049e0aaa594c0cb04f21694594873f0e5e169431680cb048e0eac6c08d3317ef0a74165861d15c12ca6065824707520e94191829d15cd21ee15e80cb048e1cfc39783a9191612546938d292ade34746958d2d1a3218b414e832304ea18745774329857a15ec01f83b701962ca4645832904f209043dc8807180d0ca615e8d1b021e15ec01f837101964cec69687b10f721edc083878b10d604ec694832910f634ba194c63d05fa0bfc338866f06460ca4a4386f50d7a22543fa4b2996520c6a43cc11510f12fa62bd803f26752ca643d80cb07520eac6af8d7b06462ca41658d4290f70774384852290f3191c23947758eea092e2108c788493032c11883a70756092c12487ad0ebe175403f82ba8fc7)) (q (ReplayFast.packedGroup 6 0x124406683cd045e18ec1de8883112e1ec43dc87b7105e1e2c435847308e24ccc338866f0a4e055c0d781a90e8a1b5434886fd114e22a442087fd099a13cc041800b00a207ec2598c2e849b015412940cd88ca0114066415b9a1620e2089c465008a044a02bc465008a015c089c111019b12cc730405788ca19a402b863b09220114015800d019a392c72d822f0af2020ca4a85530baa0ef441787af0ebe11c426483e30a8103363348465019a056c3e78c0d0f9e15e4066815b0baa18ec248802b077a20e43d6847102260f8cabc8882822700342a984c907ee044a0adc22f1d010336066822f0f9d03362b885d50c760ef40ad80cd0f5d056e3d888830f9d033601580570aa618ec248800d077a20bc23884c907ee03343af83e3022712cc77e40cd810639dc053861a80af1f3c06682f70056011424885e50baa18ec1de822f0af2015c99d811102261ec43db8bf917ea399472687c50f5e21ac45a939d275e19c433785ff0dae1d1434788690fe60d5a066c0450f9e015c08a81111ca1015e2488579001a00ac31d85e526761edc435866f0ce21d1411785d5077a1ec43d7882f0aa611cc238852709921b541fb87e100ae12cc74b40578d2e08bc040939d0ebe0e8c2ff815b019a09341f180570e491f8674d8eff01020f8c3af47cf896639f2334c46509663c9230dd32b267d15061fb8e5888cf21e441b87e088cb014c1e743e58dbe141a1e6c1b126564cea043c5e50839014e02180450056003c00684610ace152c2c083cd0afe0f841f284970a82019c79587cf26c231046218e49187a30fc99f87b10f721ed43b0877d10ee021c2a285430c7e11943218f17084a3c3420e841b09f610ec21e84311e020fb4002805300a2119c0d381af0352148c0fd86ef10f5119e05780e50c82117a043d33f0f6220bc08884251e1a10742768c0680cf0034007802b07ca125c2a081110ace15240338fbf1eaa3ee414882410f621ee43b0882f0ef219a47cc83f507ee10c4264808708ea13b428c851b02e30e6c1634087892e159c7dc829104821ec43b087b90ef21ecc3b186691f321ed443b878b101631f464081110a8a150c31f84670c863eb41ce8fa308220014043808b18c605ac0b884eb03f61ab430d85b498c704d403a81a701ca148c22f86ef0c2e17c2334cc631f59019e006800f00560f9424b854100ce43fc2a5842521ce106c2188669052e4252334c56721de0e7486d858907fe013c1f488150ec21dec43680770b6e03944d14067801a003c01583e5092e15042a585670a920a4433480672586106c21882410f621d841f492a508764b5a033c083092e4b9c148822f022200ac00683bd04821ec43dc880b105e1d7c3bc877d009e4a941fa83f709921354638806700fa03b48cd40678862013c95280831c5238b403392d7015e11040d3851b0a4613b46418545082131c60998065015d19a6006800f00560f9424b85410522159c12087b10f721ed43b0882f0ef21df43ea88770cd1268e30b845e90f717c430dc61b0c32219a334c4970a96159c2a4887b083610c41f489a30a96106c20e86692316187417982c9186b0b0c163837f057519a64d1852d0ace0e7421f843d1baa45e494f861d09f6190422f80ff044e138c59484c90cd1268e07689a3073a45e243dcc3510f6109495e4c35884a4aba4d1c0ed231521ee631887b01da10948c0487b884a460494383f507ee110426484d50c3a10946f791811be60bcc1648669034e02bc040913910c30aec1c282c68cd3148c28d86ef190615142f84541a5d243f47de8f29267e1ee43bc8541233203b496a8669084a4b02334c02b073a4a8c0278c3500e91506144919887cb152c1f2906720d23f4c79e933f20c21ec43dc877d084a413420e841b09f613b479e9061084a4134417863b196e32ec82b843d0a8219062758b290eae1d022a0ccb71976117c21e80e509c62ca4264887a87cb0ef41f28e651c96399c717822f0c764cfc3d887b30ec619a42a084250c82396a2a0c4250a82396a334c28b1c9d19062b38e5d073a39642c486408a83159c72e839d1cb2162463843e58a96159c2a483e50cd221842a08fd720a20a4420d824108621ec43b083e9208e10ec82d45418a96159c2a485411f9a106c6478c8b1345323e14b8fc0991710c4436876107d23f2c21d8fce9347159c7e7839d1f96340c5fb4541852209043d887b90f6a1ecc3bc88770ec6268c824876118c640ec1fa83f70886135c2a0861d1fdd320e27686df10f711d43a0800910f531b628c81990a451506825846118da15042f886ef18ff14642918c798332143a636d04b18da17c42a0c54118e3340c2da4c6d9946329c37786f70a32148c81084ff03aa085a631c3ff009e0fa403b843101ca115a4d1c41d1346106a62cc6ef0cd5268e14882410f6213b4417863b1346301e603847493470a4412087b10ec210c41f4852d0f721df400489a32082327481e84fb087a318c43d8741165313ac34f84e293470a4412087b90efa14b41fb843b088a32a482a84fb09aa1d0443d80ed1fe121ee05781a70a461d4427548619faa413c2d3841b0f6210c43b083e9208a10ec82c4669884a41ac7ea86690a8241ac7ea85a70f661d8c3db886b20c618ec8358291198232f4430887b17ee16d4822861707ea0fdc82c84d70886146422f8523044e) (q (ReplayFast.packedGroup 6 0x88450455cf809e5584685cd0b00ed5736186831a90ff16b443f55cb9c7e3ea42008f86a903520421c55c9844e3632ae3c223263557161e48404ab8707c498f55c1a1920a2477955bdab7a0a5c1458e78ab7f055419755bda1d60a2478955bb8e9a543aadcc15502f156de22a8daeab6b10041ff90beab6739e4861840121d556c62d6931aab571624a4e55a9809e21c422c5589ab123c52ad2d30b02d1533e34983450d794c6e3a7931b0a753df6a6781789eeb47747be8f7108423dd2acfc6f110c556767938f09084a3912a7bd4f709d5566e2c783ecab2b068c0cd848cab2712cc98684a320c2044496c534b89664a6a7afc0310b4e0ffc027934a9eb7059c19f4e339c663d6c1ff8f5eab2300fc120464f8c9e1ec2ac7c74d25fd4a86793927907fa4a82abbd5770f69562693383fd251d4bfe11291358a764bfc078424d8b1e09327ddd1df1d960ff48f54685a26244d41fe8e9483d74afc7dd842324f107a63e987b3048106f64238fee837706ec0f481bc82ff1ccc395868482f705fc0f5817aab0b07c40db557b8fce0cbaabcd4df270606f2ab7c3f501ba0b72aaad4cb00c2184c6fe554f899213a2aa5c4eb09d2128426e553986ba0c6aa96d2050c3a480aa7fc347150553ee02e826ca9db0a4c13d8e68a427484c769840123cd539e25983d09ea7432c7a9842321c94cf699e90f6a997018413554b59cd209fc73f50d19cf243448614f019e023ca41fd8ef6a967017c26b83f68ee300bc3b854a58c3a499aa4ac61308a9521e34981552761520e3a6946d844614ea9e6d0a3279a39baa0bd41721d951262599478a8631104a0dc06107e9505e30e90eaa80b3a0c1fe90daa1a30ff48685401861e4cda9e6c3fd21494f2e25187bea787520c29d53c1805e39ca9d7c20f01fd4ea61ff840124a521c64388076a72708ac9b85361887a18d29a9c6930d794cf6863842121c14cb60cb836c90ff1d2c349861f0d7a225443f532b81aa0b7298dc8591102187a980c2db0c293d267a490c1084a3d127a4c42708423d22961c1fd041203fa7dfd27d2586108c7df4771809a331c3b88076a5ef089c0ef52d5887a4de2946c22701fd48be17585b68e2708dc389490f86e2243a65bc497196d186e01b861a8fc700dc3f15221aa8e532a8c0c60d2a7145e639994eca277088c996430b8abe0c2a624c5711891015e2b480569a270a646894d118ada344289cc221296535c61128d70a22b00dc12050ef80760902696c56d1a59424606794a49fdf0644a3645378a4a14da6f7c1631bdd23e635588f8890b1a8c2424fed86e654927e9c4a727851d961c38764915f0edc45747db84661f6a441c22f110512c6258954a9f47035c9d4499b8a5a4bda487c7df0176243a4b8d13b05964472487c97113360dcc4874f2da15e0a1c14a8e7e9dd302042ec82aa9d3713d420e4e978b22164c3a0432f8d260cba728c2af09993936049808f05c138b629d94db087138a63a785ef2836537a710c01f002203f40e980be9c2706642854e0f80e60d04a7e4e0b8e6e1ccc32d93e69c0f155c2a785ca9c07017c1f94dfd8b320fd26f9c05b042d37be12e833e9bbb0a4c14c9090886b032421a4dc3844e034c10b4daf9bba36bc6e183ff24c936be6d78eec9bbb37746d78ee89bbb370c9254dd58b16094a6e1c40107fa4a326d7cf1307f63be26cac40107fa44525f7c0cb04f22fba6c8d52d00e9363629880d7042d23e625294fe91ef23dc47c85649b0f4884210922e9aef182c2b24d7185d6031ca7394149acf03242fc84389acb027427e841c9ac71cac399870a9abb087c0db4d4d843e06e269dc74d29f5102e1dc87610f5e102c1f44d2f8c7a0bf2696c3fb281534ae41784709a4f0bb407b489380764cac120483f907e224a5b8c74d16e1204e40987b8983b00bc60e4ccb8a5e14c466543d78b020f5a692d3291a31347624b866e9a37553c1204d19807604e264ec72d0a5e1ce42d28cbb19391dc63de87709a2f00fc9a94d0b8ef62052439c8730b713426026952e9a0b07642968cf7896e146a679c5d70f5d32d611293008cd312ac33442fb85960bea653c04d263530366538c0d28491ffe01b87fe994f32d46538ceb896e328a672c1db0a35331e2c5804d050a094a660c3bd092622ba653cca7084a330265accc71969337ea67817699b315b420082910b71332e68483f91b29331e6f18ca30976108c6d54cc58a5e13a265ec28f10b932ee651852f0d0613a265bc63b10f64cca658cdfd0e7a1cb4298862d08a932b62978ca98966138a651c52f09c5327636784e8992f088c648c74d0a76323e9f086bc9917069c6034c838c7a19c263ec15704461d24638d40f0a75318e1a39326987b01343af4c2f89660f3a606c52d0a62107e04f85e5083d301e377851e97eb0e6438648a78e2e14ea2ffc52f0a5a17fa43dd4010ce121a619e833f060a097c2b247fd896e0c7a3e7c7cf0a751fcea0980fe8fc31d3ca0a87cf910a1892392c0e508b91bfe006854926051a5e16582528cd319349e5464583be146a2ffc3c5272515063a486fe899b1bac0d1836e879b0dcc53c41af8c8a1b5c17f41a9846e0a72089c061289103361c193c080af0a5ca0b405188ca1f3c02b866908ca044c028863b0922003c99f87b1105e11cc276841d0966109478340518056044c334857908ca) (ReplayFast.packedGroup 6 0x8b25d3c12709192e6676a83fd23d101ae0358b8f17161d343488c8f2a4101ae0358b9b2d3a2e9a035c74d2d26481476591eb21521a34347869100d60ee4117857517320904a6e8cf30f615a761ed91eaad3749a494883fd1e2d5a5eb4b8b608d631cac358969987160ebab43d687058157361bf95ccacb32b14b27c2eb15594f8617593e128a62cb2b1bc7330e6e0dfcb04c3012c6e0db2acdcbb905d62d12ab9c1872a794f86175968ca5ff0e5c0bf4c2580aa566a358d3e12ca655cc23b964f014617cc9e283752d16591cb4485250e9a5824037845f2a423c5c97f8c251e2a214c35880c710c61bc45a25573a7c255ccb29d62309d1593e9f080a308ee13a4b1193c506ea5a2cb299572ac4716442e286030c0e588aab9c4770be64f141ba968b145a088cb048a372cde28ea9f0c4772c9e4f141ba93e12d3255ca9f0c4772d160dd49e280a327c2594ea3e9688ac9f171414d8607046e594cb2c964ea7c311dc9e283752d164f845115699868a288cb4bc2eb16495a563a48e2c8d2b0e4434a5693844a3242b48c74b146d5a3e1f78062a8fb1d34037947d03ea4bfab44d68917215a362f78b4497532ea4519568bad1628d25d4cb3b05d62ea2b45d68b17614f1651c93c5176d0dd6541837513d55a2e1758b3e94e327b454582eb14e15a261758b36ad0f024c05f40218026008405f5685a6e207fc19f4d0d801a3432b41c0bb2ce55a061ca82beacff0e5409f81deacfb0fec22c567b872e0b1ab3cc745176959de1b882c6856b0dfc18082b4aceb19e41828318ace70e5416356718136593216bd44f05ad4f0e0b384e888074f0c201566f8bde56c2b36cac316f20dcc5da432b82aa0caab35d23b0c3a48e2b34c423206d11fe23f850eaccf17bca0e56659e26187478a566381ae112ab30c74d176111fe286847f0a45597e069806280af162402b565d809e596e018934cacb30174b1c5657843e088c52a55a1ab4229f2b2acdef2a0959362ef82baac130e5c0bf96090549591e2be9608ac8b089c05d80feab0b1d3cac256418b320fc29d7c1ff275d579600d8017001a097497c80628c1f2ee4562837316f511de39b84e909d6591c05996450c16035cb20860f2c32112c26e84770839183eb2096450c1e591c05980b9017613ac274964d0e7e03f4af284d3094a11ec23b84a71b1a06941bf82c106ca0c72af2c7bf0e6e1374af2829f2c12381c2a892faac8359143059647016602e405d84eb09d2593439983c1088a11041f784cf2972143c1529609282215f42a880292caa0e5c0a19640acab1ccc39582c10e1a0aec28f836d0236131ab22d64d2c8a0a92b29c0611bf911e639b8478ac8f13ac274964d0e6e040416185df2c8e035c220843d01fe07fcaa584dd094622c223cc4dd08f20f146bb5651872e19e49ea430b9bde0c2ab26c2a50c521714b2696192c3e593eb2784e8ac3307fcb0c564f8e6e137423c83c527cd59363038dfd00c20a6a430c8610585592e540821b1585592611c82c2ac8f1854b22859b053d55e610f9578ac8b1cfc399873d0e563a5cb04854b0c2958e639f87330e7a1cacb1c56438bba106ab20c51f098d58fe39f873d2c7b02440478216ac77016c1fa5639a79209baa5cc1fd2971033618080cd2c6f081c19e56358bba4de2b19c01f0299541e1a29506ac631d1429d562f82661d24ac2562d8eda550ab15c189265d21fe1a2887eaa0f1d1410d81330cce3742a31c21b28c511e623c84dca92b1824a4a4771844614dc42b88950e9a0554a83877129e14cb61c0932ca7df435c0f893eea65b0c1c99653ef82664fbab14c34527c1589e477834512b9589629b8691191d588e39b8def266e059c6fe94c309b941ce744828920e550c62cc9430ac4316442e648ab8266088403785352c0a21540f888aaa6334c649a9561f846e0a6ab0ec16709cd37460aa86931ba155ee19e833b02c609aa3b7d57b0edd58661078104a7c3088c29b93e12c31586e2d388132ac158663a694beac2f07f41d85615825606d2a06d40d0a75584e0cb83812c230c041b6560f846e08ec19d560da7c21aeaac2c21b0a76215c42a87930f3a56140bc4bf58e661cac5fa560b9fda0dcc0c394d0ac1316442e54d778c1e35da277c4ef086d581e183836cac0b04cc29a9603a81a05dab00c197019957fe020814c8ee31dc49a954c384760f1432c85649117530c12b888aa97f543ca5f9352abfb0e3c1d755fb860a0cf2a07c2230a6e574c42b50d7844604cca0793de8e2b435c1fe90c888f311e427546bf847208dc99546bb8d7e1c5435d55f98d221af2796cf2d052642baaf7d5ef168957de3a48532abeb577431755f3a9b64242413cfef104e4242af8c20709b9383e0aa8e0e91571e746ae4699819e057434c41b7915606daaf7cb430cce2ce2a40c24705391a661ed8699290157b6250850ea23b13a488e84ea9d1b0a2c1398e8cabd7128c26e55e58e6e50c4137805d09b943aeaf290eaabd316cc202511d88ee1efa875d0eb04e64472af3c7d30f655796145827f20e541de14b827d051241daaf1c3c9085d578609981baabbf1454a254dd19ba21ae2aeec60708ad5236a4680f0abb7503c29a55d986024cdaaebc50f0942148aa5dc38d2941150610d874529761502aeac0ab1f4d574e0aa8793112a05f414b93528ee31dc463855d18446))))) (q (q (q (ReplayFast.packedGroup 6 0xc09b56e7851244523bbc04f0c3a15a414b858907fe1dda3e7c74f043e1f3ab72c111021e4692b71c5912b195b8654f8b0b06e62bcab5bc74f0e922ee2b50d6b7160959e624c9470a67315c499c4c49806a3122980c5df260144160ec9104acc31d34b3c565184425a82afec74b2cc157ee36d9650abbf1d54afe55bf8d4a57eaaaac3452b7d519e3009466a22b15d488a532d8dca4cb2a65c6df2bbd3d6e3558f5aa5ab1684a6544858bba4b520b0c1610909019e2488066881716242054781846a1e020a9c15502a5166e2cd9554adbf11046fe56c1a2ae45242138f60ac0748147bb842723bd46461119602a1d716442bf85cc84f343ac13c4ff3ad823fcc8c84279a116461c13c9102adbb0e3c3ef56db8c520402b6cc39727a938963a58e2495ef06240c38af6a96b035407f4e8b9d1652d4148827722415aee1cb87330e565aeab6bc59b04d15b56157969eada72d7c1a08a809efb2d841a08a829d5f033c7be46238e9e188a746ce8d1d5d5b3618093eaa603166c980551380e62a0a892d1252a25576e10f81332bb54496758829121253a3e747912521f609dc7934e8fad9a3a0413c8e8ead9b0a44b6656d1a2aa45242008e9ead9f01cc0be4e3b9c760fec72252a388020ff49514a998b6616c454c4e8b9d1639f413c8f20a96b43d41429074a0ef08e41604e8da0ee3a34a5a547197d215ec01f9470ad9b41e414290faa037402c80d849320253a161468e84ad97044424a93d6ad930c7cb168318ad8f15e48cd52798ade15d42bd9278ad8b43b421090dcad7f129c3ee5387a70e15e42bd916ea80f501c24c84952415501e8f4849723c1397ea038e571cbe124c7335407a80e126424a8f1ea80f3bdc24b8eeea20b010425687dc9d5f441475796bf1cd94416882940720d94416148827722095b0e757828f1cd95b068c884970932459ab5fc29104f23a12b5ec63b0ce15a968b296a51d515aee680870ca8eb087ca3a56b985d229bab5bcbb105d22cfa680c6871a0145d63df84e8a2c33aa48c3840122c93a96b0c94b9020a3634b1d46798cf23abc75283fb1d4519e68ba83ff080245820bfc7330e561c340bf867927cd5ad63a787cead67182c9b39662a407477c765840124055ac676e9239080248729bdc44526f55abe01e8499274d19ae31d866aad5b3d141fe8f46974f19645d356ab8076395ab54c57504815a9e2b99396ad4b0ff48b856a3a292452c1fe8e9ea2ef45b48bb83fd1d615a4610f9476abd713acaf584e89ba30d146e8564bacae592ab38d4f9091159662d68624ac4f589c4cb5653a0ba124c819536d83123572196c69306593fce9b68ff2910b2214310562d82360532b11c3fd1f2d5736420879ea913086ca4455738cfe1b3aa9ec7dd0cb521a6b078868a9930c3c02354bf856202cc16154bd855e065c1c2836e836f1b5c0c381b6a90f0abc1c382c0a79f028c15f41b7836e1bf29d8c2af06fe0b029b7c82110a911fe0ce847e9eff573418f4def87364dba5d5ced501da3dfa5d4d69714752d3e2ee843d082d28be39f873d0bbe0aecb388097042d1fd6288870a88ef089423b47d1843e4d5c0ca406b975201aa358d0910c1f536c29a4477815650e2035c6b12cf601aa16bcf7701da3b2a035c72b2d3201ac540847700d62ed43078607169e54f4b3c86b1276217cc39b822116f22b0c5cd839f06e6061c36b852b290e2d7ca64962c80d71ac423b93b100d62a1c52a949114f101aeb2b953d0e9a1ac43078477276217cc3e887f5018e01ac1a28a2f17560a74123853710a64e2416b4babaca6183a517cab5145e58c2035c60f2cae1fd42f98bab054a1cdc6f7860704e217cc2d28629277a588c0354bab87461d342928bab15722ad436b8693279e54825d5c74d2c62215c44a94bf145f51745ab47f5955a1fd459647d18a4a181c2f98737173a2dfc5648b45019254841cf81872276214c5d593890ed205545b28f5b048e0b5a23bc477146a55cca9e860f0c0e11dcb2b89eb0e9a185c1388a3b2d2e27ec50a82f5145e28a4b1883a30fa2033c0c386d710a64cbc08394d90fe252f40a88d2f1fd958dea8b82c2aa7b2ecca9e8ac7177655cca6f945d16f955ce35893b0aa7b11dc51c544fa992214a9d8c37f058d05ee037817aa6a712dc275460f8c1e2ea635896728c1f1cacb4c860e8feb5174b18460f8d6259ec23b837526a61fd4b1b93b12b36183cb2c8b7b08ee4f14110874516822ea43fb87a12ae54ec6acd965905d658dc59686b1289e1fdc3d0818706e654f29a9c6b12cf611dc3fa8a3b08ee4d4c51b4ba9830e1b5c1cf85f30e6e3fb40ca82f7059a4cdc19e8ba9029e14a434893b0a6a71ac4b1b82c308ee5a5c9e29691054e4d4aa27d44f032952163f89484ad2f27ec1b98a288feb1cacb4c87f4a7c317bcaa147f58fea11dc9e2837514465a5c1b8837f072e4f84acd965916f62d040c394bd2c5b1e6ca9e53e184421d2cb2c959b01564f82a5ec7e50fe20cc41658194a6a717bc4fd8a292c5a06523fac4772d2e0e5c51d837f06ea4f14b488a230d6227ec51482c3068a0a9c2ef82bb032a005c3fa9639112a52f49a956978d620b1a511d69714452d3e06480c7169d37366e68ba0ad43086c4fd569f86fe0dbab4ec2250a6d589643e86f88d631ac415254dd8e66594497f93e699e71d34b124c8f83a2) (ReplayFast.packedGroup 6 0x46dc84e91cb2386107431d888309da55a2033c06700220f42033d7672f4e04ac21280a300ce46b4ab39099079e300c1e883e1237a426c8da51ad80ce5d9cbd3812b084a028c8d690990b4a0f3c60183d107c2470a033d7672f4e04ac21280a3213247148e191ad0b4a019a8e2d7a70256109405195672c360f3c2c0909b2382125c8de509b8a960e741e8800f00a6106c8e284312135586e8da8067879e300c03383d0a1334efc2679099235a3af48dc95678afe30ba8d6d423239142669df84c921323af4ab3909ca1334264b0d91acaacf586c8d851afaace1ee284dd09b235e5c9c1f457a98ec20fa2bd3c4251d715e963268ebd89ea123275cc3cf07a2152c75f8eb9001e014c74d8ebcaf435e84bd191cd07aa46a2bd1c57d0afe46aabd0d0070afa4022a42d79f0f365214160579f830e0dcc0dc579d8c0e0fbc227579b843e14e442484f0aec31d4431497609ebf0a447af579996160bb451d579785963ba23f4c1e10fd2077abcac3d50491529e29794a6af2715542a685ceaf230e44a4f484b88a618d2415c65306191db615982c089e706543b693e083db102436c81911fde13cc42581ed105610dabc7c0a3058d55b61bf82be9ca318ec088956c81f30dfc72840f381e607b407c578d874205543d24bfd81962ff413e8cc8af1719942f686f8af13081c1b644f38a76212427957878eb25a62548c38b1a062a44bc2c759075d5cae14082850d795c0e3ad83aeac0f1b94b0353e18e8e4f82442c8852829440613a82771d3d3a167429100ab4b0bac2fd87e0a037501c80d4e1b9c363eb2a1dd33709cd50a608a972a8a7b045429e972aa84b15bc11f4e1ba4d2378e21392d69b6f1ad47cc4db38b82171c2b24da78e620db26d0d5a5042d12c65d384b10631365e2b9856d0aee4ba26b5c42721d935462a483f69a6f154c2a585ca9a5f08e4b814d1f8d420cf2669c3030671317e2bf9428982f4f9c3164249982e36cc669857504920b0462f824f02e6354468f85d91a6e378c0658d6b064608fc3d883150f8a041c6db82ab001234ba62fc2492849305e69b80cb04e6334a124c24918be0eac1d395171b2e10946d942499b660eac1d395171b2e0eec69b80cb014605cc669824f1aa209cc2ba823f0f621eec0838e1b1b4e305c01891051b42191c1244e1b9a6e032c66982730756091c1d2829b15b5092608a82492e5537e62c585b69bc7032c1658d1e9b571b2ca1d46998c021a6239ec23301021d7a298c0ed0eed0816102853108aa37e210ac52f0a625d92102c73d042a36aca088204842b08142968531271e378c2108e1a840b0854102853101fe115c6fc4d1b8af2346cb5e473d8e7a1cb431657838222125cbc0c63b08e5400ebc090090926400abc0c499092a471abbfc56f0522169ca4d8bf68c9f193c120577d8eb618b2bbdd2d501c239fabbcc21f29b15dde11380bb03c55d962ca83f083430684bb2577584560eb2bb9c4492ec64c4abb8d75d089d5dbe25a8bd4906b54fc01d810f10691c862d98720aedb068c375836caed7383424a8db4aed315f434457678a9a0f3abb2c19d00515d8e10484470a1d5d86b778740aebf112422587372ebb083c26e575b8412143abacc6df0a1d51960d19464aeaf1b8c37385648e4301cc390575581ae113aa10c04526091c861a38720a64b15dca1047218e4207bc0fc87192649040e06b8102aea714945de5751802600940a65633801e58caba7c5930d461592ba6c4cf094213d474d855b090d5d2e0218095017d5d262d38cecae8f20dc44657458a56149c04685db08215d0e2518c2aae8312ec659573f899e377ab9ec01902995cee223963aae730104610814cae6f043c1918d2ea843124c1e594212e6b149c294863b08d933f6295852919f95cce14790eeae635084b96572f89be508ab96c5270a52044423742ad8ec255820c5c04f07cd02263e28089055a062c3af572b8c8e0bf2b94c755075d0aa62bd82a8a69b00c405f80e526995c9e40a87bb0b4d5c9637b85710be11dbe086810b021e1dbab91c3a90d421d02631c22100da318a043c09f010d56d622980d5263a39fe0308e7ea5df170c2de8564a25f1a7c3674e91a5de09ba73ad12f22660ffc74847159cea56d438a4e7f8b420fd273ace7f1ce60fec73a57218aa6152c2e755538af2554aa68c18729a2065206cc01701b209b498e571f8caa19443a0571d8d461d0432a84dcae371ffc14582f18f6a1f541785719a77a1654b1d8061263907a60f482f0ae2f165c13657158c9619243a05713879e15fca045711827e05149fd570f8eae4d1ab2cd6590e3e1af2a70c69d0d361592a1ac759278d21eea1a93688e170884a70407d8ea21c2a03dc07d000201ea426c577109a18f443d570d8afe4c12b83d707160d37366e68a30ae1716743a057099d2e172ab80d7010ba15a26b448a2c97332e648fa570795b60bac502570582260b8c3099640ae0708dc17256598e965962994c03b04824ca409a55418abe1584aa08028ae030a6c2cb85caadff15542e556fd8bf6218ab3fc5552c754bde100820901764bdcb3f81452a515bee02283d0adf3145c38856f78e661c9c31656f598ea0b02b79c67f072e1c42b78c0172b155bbe2e185bd27015bb62df85c527015bae2e487570c655ba62bd84950ee70444aaf413d81da1dcc03a4137827a)) (q (ReplayFast.packedGroup 6 0x1e0ca694f53aa720c7a7a4cf491ea54d3ebbd82e0a62f0d1c5435313a162109c85152cb9ad63d2a95fd4d31bfa0b8a8e4c7410a02470a50bc2e9142d470eb8f848ca34f469c58d51bf88a618ba8dbd05b092a4b2a1c2c5b308050d861c3838506c2517c28f4deb884e108c6f551b5843e50728d8c5e306c60aea8d6c427257d46a656d946715fd469e50482eb15bd46960aa834529f9468606786011c59467e52c82eb13c5450e52f82ed13d544a65818af31fde2bfa884c2af2ad942761ca81e4a12f534cb219096a133080439582e0a12f18d416f50078c9a1232800d4a524c93ffe5848bb705da28e27fed4d30c693fee1768b009f872b8c1758a0c9d7f13b4bc04eb796720ba45d0427f8ab609fa44ec89d16820b9c51b4dbd871a4ed268bc0d701a2106a17fc63d05fd316605a9632952318240354a7f858e024c160487b952229fa421c57b1a2d1ffe96a878328564cdc1fc47d381aa0b8a232c46507a1194606b860708a64c4a30dc1892f3516d6a4985388a6316c43a7887a89971a440ab85f9019210dc42184ca87c313d45d3427f85664cc2121d4f909ea1284b388ebd09a6156c121409989565e92033c067084e450c1f09109013209fc3ff909684ff026413f861d0b1615a42138067234610948d087b10f661f143b087632f2e16d489486ad0c6a33fc218919f00aa553c1f643e1813215a4212842700ce46848d191a72286187484b91430ffe0a2c3e6919f0b121ecc3b185b50d5a467435a95812355094601685308487359410b409980ce109c21291a123460f8488487cd233e469c8d482510132165c7fd80a3228619441218017013e09ac7fe82e08487109c03391a904a23fec1f09109084a46848d187cd233e450c32891a704923554121861b1d7e1f4c98a87e38bc213ec20e47d3ae421744229841a8487109c03391a904a23fec1f09109084a46848d187cd233e450c32891a70b2e028c135826d0f8e13d412187bf275e347c2744651806a09c475b9097233a013c32847cd887639fa30dc067084e450c1288ffb006a012475b861b04e2425c8ce865182ea04f230dc65100ce109c1f09109009210948d091a7234646a41288597046e3fec1e182491aaa09a43e384f509f6115c8d2843d0826117c31587410f9a173cbd19097092e186a3e6c5c329c11f1e043942b08311946033842707c24424030805d084a46848d391a32352094404c83c32bca090c20e8d1f2e41090e2138067084a46848d391a3235209441f091090b2e3fec01a8d5509da13d427d96e5234a115c21e845f0c565c8c8ce85cf2f46425c24b863b2f02090c3f14099846e0f0c0518209041e016404c86e309ea04a4023802887c3109c03391a907c2467c02a87c70ca244a421291a1234e021c27d91a3087a10c42c782491aaa450c84b8273222a1ec43b083ed09924c5427443e180ce109c8d18425234210ec3e34251884e019c8d4825107c11b8e04c843f08310f8603384272212468c1248d55234e10948d086e309f63afc98a842700ce469c21291a122121b8c27d83e118b2468c3e38431087610fc8cf858f00aa36f41f688150f9a1eec3e985d104e2445484b47d380ce109c88491a7084a468498e91432f2e44a4a8b836d070a0e1c29147c7884e019c8d18425234218d422a84572252185c072914305965e5c3e387d305e609cc84b4ebf8c5210f422a4b4f8aaa15342e546e380ce109c21291a1010e44a4328c42700ce450c84b82cb27390946213806723520f848d182491aaa469c21291a1046e165c37191a509ea09445a7854d2e3e194431585cb269e1462371c42700ce46a475f86e298b313f40e1851a8dc7019c21384252342469c6aa824923463adc2cb83e11f8613ac37186ad084e019c8d182491aaa469c21291a10ace5e8c2e190970d9a1b1422a919d087a0a343a0911509f61edc28c886b18b13f0e1f08fc30b8e13aa7e1c0a3084a109c03391a123463ff42cb823707c20f0c8d38fc31ffe4e04bab85189fff09246aa93169ffb4d841614fc384e2109c0339097222a1ed43ea8eb7228603b4ad34ebf884e019c8d48597046e0f84095842523420f0c1248d550a8a14fc31b863b2f4246ac2b285dd0bc2425c36085cf0b961a2413886170dde55dc88a46e38b9a18ac31486e30bc21794b918eb984da4eec02c82e08dc718a43158597046e0f0ca7085652ec21d04371851887c3109c03384b7234d019e1f080671d725bea033c06707c2401cab390049d730f4c260857f23910f86033842507c23ae498684b320090f8603383e1261a40047e18f5f2e4e03941f4843108ad0f86033842507c23afc1ce91bf1a0e400275fcffd1a0e46c21f0d1b71a0e3ffa1cec39d08764c0c006800f2b060fd2033c42500ce0f840078ebf260612cc84c91be9d7f019c2598ebea13715c431d93ff2d793afe0338ebf0972472a75fcebf00ce1244027909d0c3646b21f0c0670946470c1f0909b00cd0f868da83e1009e019c24884b90966472c30d909c87c3019c1f084b323610f861f0854b2606003421280670aa60fd421d84b3236d471621d83f4a387019c25991bea36b019c2598ebe87c3019c25983e100ce46b625191c287c3019c2488461022246b425c83e0a35b12cc033509b8966470a84cd1b7073a46c230dc111077a00d411788830c3655fc3d843e1884a) (q (ReplayFast.packedGroup 6 0x540c11442bf89c62ca426e422981ee08a44b981bd1222264410f8977130e0f0c1e2853510a6211c7f7898f0dbe143c1c782bf13290e3e0de8911043e03dc114897312ee261c29a8853108e3fbc4c783972d761b7c29683ab0ea650249ea87410b4a1974360868b27ca265a15fc61708aa52e2114d6bb28ad06f607b815d844e02eca5a40f7837a0574114939d2bbe1b644bb82bf1b7a2454491891f0e8e0e3c07b8906871f2474b14978712410afe6de88e0845305740de86d911860f943aa838f057e222c4bb939d04520ec21f2c3c1078a24643df888b273a0f9448f8939138e50d49e3806d02ae276c3a1834729de27521f2c97711ae234448a89b1126650d41f289b691a3235c07b8dbd120d03de064822100da0bb407b946f11a1235e3a18747278e248a468c2ed019217e4a5788d1122650d44eb4229844208a448a8907123a247c064806d0e9e235c29d49199b7a242a468c0c90bf20bb42d793ac918705744708dbd03791dfe1c98920857f0e4c485415d837a1b64468815d057e4e844bb83c1078a1dfc4dc898312de2764064839f030e1efc9ce89cb13ba1d3c89d477f871625dc48c83730efe2584445939d126626d403682ed1d411dfe48c8187073e0e2c10e852b019226f44b488c311164e743b4893713aa1dfc0368d26937b0874a6f87d110aa0a9c3ce82c5124f028cbcf4919a74208744bb897512b625f4064888b273a249c4bf94cd29bd235e1769418857f05749d086d9043a25dc1e183c5074205541c588d7057e25d44be852b0192537c4298769030206244bd850f0e4e5a6215fc21d12ee0afca4789b2857f061c0aa83a1043a14ac064876903f61e6c3fb979f032a028c15382be91af0e2c10e89b91306276429580c9030e5e3442f94152e0627720aec6d912ee057406488f282bb25dc46b93a10db208740ae890311d623b436b8373030e0e2c9ce83af11fa23fc394944f282905764bb88d7274205740c388ec91af14ac479415d82ba217c48194df11f905761d0821d0f4a053c0ae855f0a9e15742ab83c1078a23dc26e87292d3123560d3851e91a3577c0de48c387820f140aa815712d21efc4e246d991b236f446186d911b62344aef88de91a34e8446587d1054e50b41c58201293d1b6636c978711b91b663a78dbd1186087c4bb88d10a76216c2fc852b07820f149d088cb073e1b64467c8670d261a4446487bf11a91b661e183c50da21b5c36c88df11ae1d541c896170a1d229e46783bf078211746d7481f903e275c3a789da903f1d2c3a689d48e2f17bc8c44437a59e498c21ac421255110ce48587bf12310f962d78c6283db0f0c1e283e4837b06f430481ec837b26444668977130e157c2a783bf07820f0c1e28225138206f44c7946512e610d421b899f0e921b5c29d88550f3a21f438b8433103e265c41189110a26262c34486670df2108492a482381565e7a40fc43512ee261c38b8433119a07b41e0881f0b92261422b892b00e23be240fc1ed0eae25dc22b86328e2f23344bb8987044a10dc4cf87490a76214c1e283c3037a263ca328973019214acb4a95490e2e26341ed89848e2f183c4cb88cd12ee089421b899f0e9214ec42b879303da0f041e287bf12ba23bc4c284571c1e5bac495460f87820f14349869112ba1efc4c6443792ee07b422b93b6886b23341128977130e032421a87170c1e10da21ac8cd12ee261c0648225103e208c215853b226a214c41289bd0869208e4bb83bf0786028c889481f903e208c4128859114e10da0dec977077e0f0c0de911388ae4daa0dec8cd044a25dc0f68023002a02fc0de8457268d27064bb898708ae27020dec977130e1d0c393853b297a214c0de89729c5b0a9c3e849c1919a008c00a83c32a46263c4b18911017e57524dfc30106311d9615782be83db26544668977130e17e406483bf0786264422d82250e9e26fc0f6899f0bde5a549b59267014626f489a41ed92ee261c1e2899b0eca263c0f68972937f1d3c46682250bf2032401183bf002a244405f80ab226a38b47c389bd87fa26124ddc3732a8525de3098976935f25cc36a9465131d25de1e083c301c211420f1c1e312ee5284432c86509c5253e1df83c1135d21961e083c50f7e13ac43286cb129d245e1e083c30c0e1142432c3bf07820f1448b89bb253e0ff44324917877e0f1443289170b924f448f19113050224aa4ddc3c1078a124c94983fd1e3126be94f83fd24ed25de0f183c1004e00540a689771f4624541df83c3078a0f2492d8b2909c61374103840929aa246a4bbc8e1077e230c03789771de212547304977878a3c624b1c19929a9253e1e48917877e0f0447ad2731de20ffc92741e3922e078c469c3bf078622c20f1c98b2942078c104819913760f041e188d30896548c4d748d3937e078c10480bb11a626f40cb8977033226ec1e083c308b61daca4941e383c626f229bc74d18e1078e0f189c1286a262a0f1c8f5044614dc4c58853108e258c4bb94d51376078c1e083c3045202eca4f88d3137e3fbc3b589af129e4bb607092ec92c723d4111898b286a270429b88570fce258c979940292c70bdc180955512c5078e0f18229131552961808d1ea9274bb44a74c178a9215542de8c16a8bf1a8419d93fd2af50e36114838d03c14ffe2f786228fd7088cb1887eb2aa94e761c59702a6c3) (ReplayFast.packedGroup 6 0x215443e84210df1244e1e090410786412c1df90330e92197410f853b10ae215444a887d08421be438d86d513a21ae435b83fb12260d1c47d4913877e40cc4218fd092230f0c1e294d50a0e07f439383b1004d241e3a3945291af0f041e188cd88aa117c461c0d708a1229637c86d70daa25ea432c3a301ee254a424c5f90bf620a64d9897712a5209e09583168ed702ac6b8475588124e62106c20d0e811bf62bd959086771a8419d46d982224ca2322c5290a4e11d21a4c3a10691183e1d896268c030894a464159914a05622e9c6170862117224fd4bb004d118e3a49438887303dc4a643e586020cec19c87312f110ab6156880087b715dcacb439987860f1439387550a0e274a1c4c7310e190c9e12b829a83c725bc3df89ca837b0e841d1893c804f26440138911043e078c0de899f01ee252c1e083c30a6a214c4128389131e42441938986871306f44cf80f7004615741e183c528ca0aec1cb82c0804f0f040f18027130e0f0c0de899f064f035cb5d8450804f0f0c0de899f2996263c0f18227004e03dc4a5843107b625cc3708389032e0e6422a8517064e424405d93d5131620a441e849e87b703dc4a583c3037a267ca658827131d0e661c481972eed0c9e4c281bd064e267a013c98503c606f44cf83bf07820f0cb318987004e2444a65898f0812548c92b83278a2e0f244c54027932226141e081e30786598c4c380f71296033c3008525037a267c1d1855f004e00741df8557078a087c29a8853104a10e484883db131e2634a3281ed0a22118c3df830d13160604137895d07921da4888832723450b4ebae845083c70b4c05181e3132a233407b894b1ae22642169c99103c6265446680f71296234c6b888cd037a267c1e282d3131e266c1cc42d3919a0f9427680f71296078c4ca88cd282a214c9c482d3054e06f44cf851b0ed6174c4b943e5837a267c28b8399815624420f1c1bd133e23340f183e5132208943078987122e0824100820f130a14d442a879d08c6263c1cc898b0a2e244405581892cee3532231c3c3078a5d621ccc1bd133e2644112853510ae20f41e4849f09220f041e2898f0a360e640ef864502561cc424e84dd08c626321ccc51b037a0e644cf4645837a4f544cf449f89220f0c1e2865d0e021c2424f850f02561912307c8cd132208940f180f71296183c358898e8c1f06f44cf822501ee008c2ae83c3078a51944cd82bb12e6244405582c506e251da1f2c8d303c706f44cf88cd0046005405f839b03c6262c28b82298d0e1c420f1c1bd133e0e6c0d382290922078c4c242298452265c30783c3037a267ca65898f07361d4c07b894b03b226443a682250a76214c4129091130e181c31685a527c6197418f4229837a267c07b894b077e0f14b79867f03b22fd4aa2892b05ce3fca0dec0f712960f0c1e281bd122226443a486d907ca1bdc37e822918f2144c399898b0cce17bc2998997132a2164aa2839525fa24ac90d886510922334063822505ce03d2432c1bd2ce62442114c6d9078208a443289871f46235a432c98f01ee241c4a54229931e26443a480f712962334112853b10a620941149091130d08a6461822910c9230e46b86d890cb1bf40de89110dde245c10482010a320e54a79422993221d24466822501ee08a44a546fd8db20f9437b81bd12220efc1e183951b0d0f964c880f712961bf44c583e511a6028c42488cd1ae22654432898487cb1bf44c8874907ca1bbc07b80230aba0f0c1e288c3119a089429d885510fa1bec1b8851928ca562a46bc5ef1329230e42486fd13221d241f286ef01ee008c2ae83c3078a1464a3288d705762154162887d06e21bea37ec6d9037a244407b894b07861bf4289898f0bde265446188cd0ca2261c483d5f311ad230e36c81bd12221bf42f789950a26263c4c8874907ca03dc4a582250a76214c42a882510fa424437d898706e2245c104820129e6264407b894b0e920894114c985018e08a237ec9910e9206f448883e501ee252c4b188d3131e028c42488cd018e08946b891350a7626544298855104a21f437d83712122261c48b8985041208044a784bd03c11b664c886d9132a1d240de891107ca03dc4a583c11186258c4c788d710a62154412887d21221bf44c383711f46245c466898501824bd41128229814608a489a48d7abee2642461c9910e9206f448883e5118614eca0e885506e221f437c865d058e23460ec831e9187264411188ee8db306f4488967313221b64424c1bd0176244236cc0f7129617ec30b88cd25e214b6112862287cb0f0c1e286d7135d0e3e10f87492866212429d422980de23ba0dec3c104520e3c0de8fa313290e3e4c8821f0e9203dc4a583c3078a261c29d885310aa20943ce887d2122528c4c7946512e65e7c21289ba8453264410f8749034e1bbc01183bf002a0f0c1e288cd017e22c429d851f10aa51943ce882312e506f64c8821f0e92069c37780f712960efc1e083c3078a17ec2f785392636215443e8985137625cca32851f253a0fec93a40f781ee06f411495031222267c1c7899507ca14b44b986d70bde46d44c8452d87ca08a407b81bd2a06267c1c7899512ee261c48883c3078a5194a22898e87cb03dc0de82292a06267c4888373276225ca1c7c1bd01ee08a4a818911132250fc153899f0fa250bc4b9422981ee)))) (q (q (ReplayFast.packedGroup 6 0x2a63a4821f0a7621543ce88570f260f041e2806512f602a40bc8c7d02aa2452054c37b068a26fc4b3406586e64fd2005c749043e14ec42a879d076a4db407b802706e20dcc00588bf12ae2604bba88dd02b24e744ed400b8e92087c29d88550f3a4db41b98371004e03dc36a88570f26063c005806502aa0d140bc4065843e14ec1da88bb127a256c0ac970312d5002e3a48189043e14ec42a879d01ee4db436a802706e2063c0da80a910a6211c9cc808306e613c443e885710821e4c1da83c1078a0c843df939d032a055ca99846908d605dc03280ed01ce4cbc1d18723117225543f0862300165e2c2c485d70f5506561da88bd12f2271c0ac88a4831f063cbba970311b5063e3a4853b10b614941e083c52eea231c1d185fb119d05460cb804b02da24043a4821f0a7621543ce81a7077e0f0c1e281511182208c05588ed28ca23ec28f81892c2a131a0a8c21f0782054447989771f4623a447888ff0bf659ba0a8c749043e14ec42a887d0f3a214c42388250fe20f0c1e2875511f6519447683732f3e06544dd93e1054e109447f94a3287e23a2025c1970e9205b41df83c5009623840a484c70a2623ec36a815102fb23cc2998853104a211c8488fef11d24ec4476415192ee23a41d189010a4a0f041e183c509d21efc29988eb10a61a4c43185f308a2083c26e8729278e23ba025c1970e9205b429283bf07820f0c1e28223009624840a484c70a2614ec4e8885710a61e4c412954f13921efc4b689ab1c1e24ec0a889b712ee05f448b845113b617cc03593fe82fb0f041e287bf12da05541d080c10402083c06b876909ba23740c88729227226041c0860e82a3424407b89568097088c0cb8749281a065c0b683c1078a45d402583451232589a025c2230e92149424883b5077e0f041e2818f098e14ec42b8853112a012c42391a502fa242c45d814f03e207dc0ab81510a2625944b384dd0daa511ca0f868b10c610340d586b90d7a161c23886652a6d063e095814902f20554485404b84461d2429283b50fce012c0d5818f02aa1a4caaa94cf066205e435c8235021e15ac142858b009a00bc99987870f7a041c3d7853b1baa078c42985fd2a91063e3a4804b035621041118491076a0efc1e2890b1176052426385130a76259c42a8821031e0444017813b0f0e1e243c5882f100a223423895331a7657e42c48d2d0cca426c2058428835718fc32f86b8831f088c3a4853b10a6211c1e083c3078a05e463e814f03e22594a2384dd0812257c39b896100de114406b88c880971f9c11183bf07820f14025817902aa242c0a49031207e0ff44af404b84461d242928491076a0efc1e2812b005e131c29d885310be012c086813b0f0e041c0d781ab0322063c0f188bb0ebe01a44af41e38d26555417f86b8835f0ed41e183c528ca144c48688b71216063461e83308097211c017849107860f14a0f81ab28ca144c48684331216552435e95552f1a0cc41688587021e012c142825302761e2c3e141ab877e0f041e28967299e26941ff84012499065e24883bf07820f1448189df04461d340cb853b10ae1e4c3f38895035e13a43df896f135a0d14aaa91a5299e078c0d58179109a0ffc92641e3832e1d341118345234a533c0d58179005e15ac65b41af87860f140d78189030e274ca328982835f240c11189df0e9a06bc29d8857112a1f9c3c9816d09220efc1e083c503c604b427484c90f7e25bc4d683452aaa4694a6785ab035618f41ff84010ce24934695888883c7088c3a6853b10aa1e746ae83710ff906be481819713be088c0b683bf07820f14263812b2906215c3c98179068a45d44b7419787820f140ab815503c505b60b68dbd004d05b60b689df1206197449184b50e9a088c29283c1078a03dc01389590746065c44c81ab068a25bc3df89cb02ae520c42981af2c56030406380cf11be26e48fd9392835f0e8c4e9839929aa4e4c0c088df018e1da20cbc74d032d06ae3a683c1078a1ae469d869303c5065e42d93de82db03dc0d78197096a119c01383c50786141c3a4865d0a4a0e341b896990e521d6c0b6890111f6238447488ff0daa4f7c1b983a30bf6214c43186910d262424475416d8eb60dc41e283c30a0e1d2429282230a76214c42a887d0a820dcc0d5816d13a2276c36a85ef0df105b6111853b10ae22543ad872902da34ec35d86b90d2624244b585ad12bd24261e083c50f7e58244bc48a587820f1449e87bf12a105b6394834502da22944a196091279229639483a3265e030406791fb12ea58244b045419242242448d891f08660e8c36a96fc88cf1c9cb4c802688670f041e286910d2610ca1c6c3bf07860f1448986d10dae1b54283897b13a2246c47d837b1b0e15020cbc1af0cba12d44b1812b0e920e549ed819711f6230436a82250a76215443e86f908ce0e320cbc12b072a0e343a482230a76215443e8963032e24ac452438d871a009a495c22302564f6c233c5ef03fa258c4958467139d24ae0c087490a76214c423944703fa0efc210926308be119ea4f8026835f12d40d7814908cd24564e187bf12cd2446b12885488cf0efc1e190332096108483141af8cba12441e284bd12220dc4188905d200a045448986d508ce06ba489d77929b2088c47049118e9219741df83c3122240cc825891311c2246c11186d50a76) (q (ReplayFast.packedGroup 6 0x2ca82483f80164d6a306c00b0c1920a600594609047002c5b1481f80164f9a3fec00b26611c4e00587128feb002c9cd47ed80164e023f2c00b25f11f8600592fa8053002c0144565801615923efc2db05851f0e31e95528f1f08ec11b833a8f03043c31e87808f0f032c6778283199d18ce3998632841b082c106477f8aa215642e74771843e542a231c21f08c508d63a682348ac7158c494476f84e64402298c2230a611d5636f87f4855300fc15445618afa5b8a185c56106151c8ea398bfc8df3037cbce46bb8eb64d1a35cc56f2e651ac625c8c028d3b057c669466587065b3231fc00b059209e49fd46278682574a0dbc373036d189610d9604846b0d14a074153846a054a307d6b32ea917f610d862686171a9418545f98e9a4fba2d5c21b2c610a060f8906d21060a0473645a3a90605e61a2817910ad161e2a885590b99158e13c82e91325157e9c18538876307fc1d8455782ae1d241a3947a84f3155c11b8239265609e22aec5af0c4909e613c85570aba157c22d427984f2155c11b82392a8e0b7439582012c3e4dc4494455f846e08e49aa42798aae08dc11c93550aa2156413882370b9a09e22aec0e10c2634ba2abc557128d00862ae80212c9115761ca90768aaf0e2c83b454f847608e41c193ea8a83086c9ab8fec89e31cc4394837b2c2e0db2277cffd265505e634981550f261f9c44a81792aaa127e35c812b2a2911e6309964288d7133c089446981ae55c2233d5f9107e54ca21cc6c30d921d02219c1d9081b0254a2d440b8d3a168a204c00b0dca1ba4977421d843e087451a43c5913a5c1a1e1c50f0a121b7c29143c182ce1aacaa543bf9eca458c213917e876b2e847fd8a308733450c541438d871a3b5c1ff9222871b0ff41fd8ee2870315dc1e5432f87fe476a17fcec707f63b42169c3fd080247c2013c63b007e009a168c6a103ed094e3ab9408846344bc27141f78ea255ca0f8d1011d0907b63f687b283c7100489b40278926554a005c0272f0e002a0dec5fb27fd06ae350833e832b1da43cd81b283231b841c393d4831b5aec318417d9f7e4f6492f84251f1d05b61108dd081e33e1c0788fa48017002c27540f7a0b6124c81740f189263eb2025c493259100767788efd07f63c82005c01d13ae007402588dd01e226dc07b89571202088400581950d622742078c0f1103e009c005891704025e42078c01d1202012c46e82210a76009c00e804b11ba002c42c92fd01e202ac3bf40f1803a012c46e80f712ae031c480822101e201bc4d5404b80164e8c01340238ea65aec316401d8046553c00581950dde12441e083c3078a13a43df804b02fa0074a418853104a211c0b6818d01ca19440c881ed2906215c44a87e70e9a0efc1e083c5068a1a4ca6795550d7216ac1ff84010c7a19c49268889032f20bcaab418da906215c44a87e710be088c3a983c1078a1efc3a685250dde12440d58155068a543c0cb8231009a00bc22b9555299e0d141e083c50f7e14bc1da8977122e181c0f881bd0182084c3a0868b2f1a1ae43b7863d0ad619c444481070ebe06340f141ab92be01bc464416d8016553c01183c1078a13a43df804b02fa00740b6845703565e44013416d832a53c44b3948310a6211c41283c30ca205b20f6c96702db25848488fef114a50bc4ad401d8016065401183c1078a13a43df804b03da23040b688eb11e207dc473801d0b4a5a4caef962683ef16cc1a19692803b002c0ca802307820f1427487bf009605f40f6801d0aae115c4bb826f054507b647d874d07861944479853310a6209442390911fde23a4a1788ec82fb002c02583c109d20f0c1e2975f0ea61efc011874d2a9e06540f685a502fa520c42b8853112a2094a67896712c242449a388a482fb1d340be88fa83db18bc025419191e207b4a41404b87820f1427487bf0046553c00581950786381c0c8975f009603943a68533077e0f046d781ed90a6209442b88950e9a23c44af89a102aa0d14349950f299e53c40cb972b005e1dc4ae7946680971d3429283bf078207b44538daf10a6089447889a9134a012c4af89a1104a055434985f901921da4277886283e30f041e183c50e621ccc16941eda9065a7446041ab8ac6153c1e083c303fe080423c8450832f088c638419180165aec46b4023aa9e002c4e2802303220f0400583bf2d76269c70381ab2b6d0646b6e8026804723f41e083c50f7e25a41a28155032a273446c822100461e3c89c89a680472364011852710ca1f943b48197065e064417b960112f906be303862c83570f041e188c2832f247443288d90312008c3b441958a2207b20c7c65d098d05b62af854f0aba155c1e083c50d221a4c47b87bf11d5054639b845081530dfc1808316802b16c49b4400b802a002c05489d5093e2472054c00b13ae269c42489d911fa0f041e285ef10fe13a43df896880970e8c21c4015801600544ec40238192031c41440158016009c4eb874511fa086c0d383c50786012c28f946512fa008c07b855d05760e2c16281a70046005405180bf28a61f7c2f789d48097008c00a838b11a65dd405f400b877e0f0c1e2816d032e012c0d38151031e519428f84c70256002c4e880a9004d063e0cb804b02da009c3a4821f0a7621543ce80f701ce04ac032894307165dd4b8188cb0ed625fa073c38b063d) (ReplayFast.packedGroup 6 0x30f64a384c68dd31ba42b24c2d9f323e3c1fe8e489837244c9df47078e0e1ce260bd669209d304e7998f3f08423cda606d1e309324842605c3ed07e9300660090351cc60ff48214c01980210041fd8e589803395c1ff902a97fb410481983fd1cc12fee80a9211092e48225fac6a90d4a15925f7c5e10e71254e26f895297374644a364b6392060c6a560d4a727a52af626c84e89467195c37649dfa9a6115a4eed33709d1276e463870e93b30d1454049d79c6e3dc41fe8f7293ab04141098ea481c7025c07149d39eb613a24e8c72f0e7e18b24e7c249182a10046c749cda5424ea477a83fb1dfd078e73a89cd03c63a4a4e6c3fb07fa3a624d4c8bf0d9d0e361c689a92431272e31a936a9393270445ec73103ed077e83b8209040222f40ef49c7a0ee1d4c0bf862c938b147c29188cf2bd90f0e1e1851a9387091c06582170fca24f24e0c67f137b1d4438649b984da064c3f28216936f137c08949b58412078610081e093671cc439386ce9363074c0e38216935f0ffcad449ad9286194c18e49ab89263d324d4d22b08023b624d3c67b063d26961d582db0b2e172c4d0c8bf0fe9267e26b83f29337046c01449979a4a54fa4cac7e109b926460d0850a931f547ca8885d0931b233c28343df8e521cdc318416989be047c0b443dd87ba0f7c327494d89be137439487310e6e1cec318894c931715e4877498785d22d12475d31d21d60b8a00dc0190036005c2de88ea8a07140c1064985919e14324c1c2e7167526062e79721123e0e9c15d4409874e102439c419f833e066c014497f8c0e58824bec4532641034606d80d108b925ee2ca94b2870b1d341128071070925e620986e72eb611424bbc3a102aa337a1d8c30106f60ec24afc95f05120a2c79444db89b613dc27c873900be5b7a4bac05d00b2085a4b9c209271a4894305844e92df1004148884292db18ec47f496b809e0a641ff8175005e01e2401c57728150e061c088030ec64ecc2a193a692d3166c9a792d492cf2d9c1a28a8892cb594c83249638136085a4b0c6a10d9d257e84a919905223aca4aec41b08321784285495b81fa20fa4acc2db2c99192634489590c92192c314862b0e712566b7f8688840b15d411f405f840a017a46cc20511b10fb610283ec91b7081446d4439840a10e24abc2052391255610291c292a708146d04951840a4c52415c2051055090e1028242929f0814b8e494d840a5c224a5c2052c79251e102971e92870814b8a493d840a3a4249cc2052e4524de1028dc2923f081474b4641840a1902329c2050ca520fe102883e92270814a7c48ad840a22b2485c20527911c4e10287128feb08143fa46c1840a1b0246ac20526b11d06102930a8e7308143a04217840a085a396cddd1e5a5b0a334c2e7146517fe102805f07e914be46a8892842b15542a685cc840b32ec102852f195208146758215183617fc6218579126e08142978bfb09c613a433484a10d5a30b431d866f111e1eec37e8287181508562ff8937040a1cb4297873900620a3465d89131946124425984a109d21ab43678215123e15e4aa8890b0c760ff46e34913994632ec49b85ff051a081424884b70966210c64d8dbb02ea24dc2ff828d0922210c10285792a6209dc0038c9d009e557c6588ccb042a130465045ff980224dc1028cc5127205d465686ad19ae17fc65882150d96337467d83fd12265aba49ccc870256303449c8c4c8cd3081424c8495188619a461649399a0a08122ffc20519ae15b420096cb19d219a42ff8cfb1272333249dc7b30ec6116249bcc13040a14bc27184b5126d09de01882771a1124e62bb8d56926f3614102872d0a5e1ce425084b709d235e464984b30d5a1b3c31d8d6f042a5abc1fe8d72926715dc9eb492b89661192491c031009a09dc03c492183ba147a48fcc431b760ff46ec491d80620a3468d491b868a0d0c69149198b2e173248bc0372aa524562bc8c82922718ec31e8ce90bfe3332486c5ad0b622a9207ac85925fa03d2485c63b0c7a36942ff8d5492130f441e7800d26811e1e147828d2b3913c65f78786879b0f3452a43b189e2582419e87270761240e34086770ac922de3a988b70c6124060ba8e5091ff044424a847091fb128ca1140f5844a03d247dc39720ed017e02f8df28dd7068c375837f2c2123de20e85e10e1d1f0606f802887070e0c15b87c10ac923ce05e80b50fc100060008007027123c601f828d266a1bf2477c11108e523b62ac85970b2a018c01448eb8b861024474c8cf034911a602080a30256024408c81bf03fa11a42e481812a22587c014829b04ba0964470964b11d22a045cd8bb3167e2d7c0aa83450a560e8c75748e9a70a14d2473c6df0e19238655a8a55158658a45634699955a2ad455e86991581237e31688dd8e6e1cac36748db8aca22b42e541e58736079246cc597046e15f436386c12e2a178c2b243ed8b325c2a02ac58f00aa0b2c1f693110499002e0058c1691af002ca6b427f801609fa469c00b1b65233e00597569197002cba741a18016068205bc00b016d064e00581929193002c97b48c780165bb2460c00b2ddd22fe00594e0917b002cb8848bb801651a245cc00b25dd05fe005817e90d3002c43448b780165372453c00b2ca922960058d769133002c705488d8016488243fc00b2a51219600591809093))) (q (ReplayFast.packedGroup 6 0x50bc13a97930b9e0c342be83188dff09d4a88889f0dfd164e8f1920f084247da23dc5930b2a13ac27487e109ba11ec47646ff8dfe078c13a85a52a222c1452f8b0915ce1a4c64b46ff83c64eec73246998246085a13ac15d0176078c3ab85bd0b8609d41d5860927ee09ec318971729f63bfc63c427582ba078ca088757017202cc05d80a32a2225f437f88c90c5203f407d827510a216f43ab86c50b8641dc46a96e10d322c14b2593f912a22c2c065824902e630546a7874907fa0c8c56b91a115d521460f1827502ba232407d80fd0c521bfc3ab897d017202cc05d951106e21b142e185bd0146214434cc735121e24a439a8b0527f21d5c46a88cf126a1a62428cb05014625445858ce9025655e454f427582ba23240f186290dfe1d5c4be93bb2822170c2de80bb04ea1b14365885112a124d626f87e11d5e1372428c85103e224d411d831b2ea212dc99e493589fe4cf2487c5bd0eae5d949de85ff0d3e006c10648c9a9720574059875712fa18c4b2191790176078ca08884b9d8e10da37fc75712fa078c9dd815d0b8616f405d95111cca1bfc83b82c10c6a212c31486c511aa13fcb7091d690971d5c83b80b30c6252e440f96072c991bfe0f185c30b7a057405d80a32a221bfc31486c512520dc43ab88d5160a2a7c383d69115e51bfe0ae82bd0eae25f40f193bb282202cca8886312c862b6c896948b0596443a0aec1e302023284315815d0dfe15fc98182c705864fa42e7800f27ee46c448f46ffaa22057444f86fe82bb078c08096490c56114cb6d8ca1258616f42e186c512a221440ae81e32db632844a885c31096078c2e1810108a616f4b6d8ca112a2214431596490d8a232427f88b082bb50fc9fb82b102ba09ecb8b84ff117200344a393030e0d212e98182c70586003c8d8427b856650fa13ac0cb04ea09ec66446ff8586580c4258f7483c7243c31791bf126a1bfc0f180b9016602eca88889f058218d41609077074e13a464187e12886324c4cf83652a760c624cfc51f23c63b3c856920d09d612444b749358dfe41dc697490f8dfe0b1a482c7570d9d1bfe1bf81e3920a544444f890f0c5e03ec07e89d1237e02ec051951101ca1cb4b7081e3057a371cada893483c75444482890f01761cb431780fd2dc22bf407d953513a246fc05c80b30c2e0394a1f81e30f061bfc4d789cd0e2a08143da87d505e9078e3968afd014624d44d781e32826154465195ea926b267c79481811c8d078e4e6871503c608143da87d505e60b2c8868d951d0d243e4829511113e5924464890e85f701342c582fa924b3b142138ed2921f4b0cb7b91bf058618d47638f7b241e10948fb49058eae18b4a0496d71e6e02ec0518d2f121e24d474689252d22241279bd6491a5d36ce6d98a869e5334547468b048337066c41444ff938a13fc1064f0b8e22239c28d4eff8036324a49ac2371d1a24d277ed64d002e58e2674c0a319d2274227fc4ff0a3d3be61cb867f004623049ea4e47a8ea2a7a71ecef91c7a10847234ef9884e108c7854c6381360aea4b2d2dd18c64fcc4b24ec7abae147a031c7e1099e018a757c91312a92326b228395119124463a489110a753a96788926308024b32463c8c70e713a6673f85951eb60fc274bc2f71fd93a4ea2c93bc9d230c1440f46a78d4e1ce2742c757001539d6af3823c8ee30dcc3b84e6583e2420c737827d20dd1dbe30496d683e307c43b78289050e3a1a731d11d0dd9396637b8f169ca335e44584e3b89ee1462705c8c10d964f52703c13f028a00a26f9d23b1f02109c90e48cb8e62232a6eec4e90d5657aa6ecd5772675375627d85189ba3091c134890b8196242a6aecd5d14f9371e8e98ec321423d7c8ec4dc3861a0c5a6ddc4fb0dd936ce585834116c93696767920d052242b26d0c5bb10b9361e6c391929b231d040a6472d8e5a42ba6c3cead07fe45ca351c6a311a91436286850f09424efa6c2c0311b2135e61e084e89aef15242aa8688920300bc4804d73868e2b1a474c8d511d135c604a84fd083135be8888421223135761a38b929aaf178c39c4d559e2a0a348764d3b8f1e34be3ab800b2a6a18b43678603120534b62c09302933f017c4cf82168dff09a437f8266935f420c8ab8e9f229645548578575006226ba695ce6d210e0ff484246578cae0c620c6c7530319349e2ba96c69a4b2fd419e4d0993ee01bc5504c3d928630f2682cb77053533ee3a586bc97c71d343a28be299df15dc2bd96a721fd33ae04a845099d350441274b778b2e24f234cc69928ea5a440c48b7699bf05d4b744cdd85b60a6a66bd04507fa3992669c6ab114d23561d387390dcb235437248cb8bce232a666c143005132c63988cb09997479c76983fd23e533162538355094a0c6a65dd3fd0d9e1a84137448f9226123a05bc0b1016d32c62f38bf4995b1d4c3164ca9928e4efa651c7e109d1237e3ab88de9943080c10980fe8c671c9c31949618eb2258264ec05f07ed326e649894b03491c1e4ae88b08e071c0c3834c9381fa03ec10b4c8780b209b2638cc711c761004b114c838a46147c250946498fb1e0c95f4c798c120b2413c83ab0eae22fc39c4c719f0a3e341ff8e3898c7259424c92dc8dcb1b942b246a7a94e1a9c2b24231846213aa626c3152a792d7e59484c709a213a24eccb5f13b22eca621c22313d5) (q (ReplayFast.packedGroup 6 0x52c66647cf8bf61f3a2c0c97528990be62c082f89947085c4898ca2891f147c24784c6958f2b1c5be837317753abe5c985af17213a6655f8ba506e62dd2743c57925d107260ea81c9042d398e4be8133160106860d0850e9c8f07440e2821699631cdc6584ddd807a48ca6e4ca5f2d722a0a34cc029023f047c34c4dc79086420a6abc687063d305e39d872f0d9d267e4cf8d569827304c60b8425084e40b220bc5dd082d370e74d855b1d7936562ee841c998b45a48ca84271ed10efe66283be9ae34b2c8614d5d8ea21b3a5f7d19f14cd28be1be95168bbb17745f7448989ea1222225d1652116462cb3c8ff08893112c22494ad0402083c51747598eb21a84b424bb7a9a611524cfc5b3133e2eda6abc99f160d34ee16194ad13952bae84b8aea998b3314a548f6a998b10846624d25a6c252b24bec97d158933162128f62994713e4246436586ca325e6e4830c98f31f445794979856625e2626c39713912f8e350884896e3085c16c81aa96bb2c1ca7f8bb68b9b154c2a585cc96ab0bb451a4b019d6e2c0220fc41f2a2d2c0e2288aeb810e5db4a8b441faeda107a23ec47d1319184646e861112052b9e5808b5d068221ea56ad62d189924364868ad50b662a8a4eeca4d13b92b5e1758ad6949f293c17482ed1441293e52782e716a9293652682e905da287a526cb5305ce29324eecfc3163d270e199831a935f357457e49a1a9ca22324cfc5b10b5a2c224beca9f05d22ab24bcc2630ac910263ab840892b703ec4ad4901892e240209ec2890279235eaa388d684ff152c13f484d89322132432c6bf10c91ff635f87fc926f1d2c5f149358c1625e235fc6bf004124a627a84a90a96107400f854d0919242e123890a921f1d2ca8440898466022209ec031027923ee1b994d09093583c424417fa0ee05fa476c4a52ad523a622692d491c30d1c51c415d8292516a00dca2d05ce2cda005c01b02ba1a8400588e1017202cc33048e1a75e006c0ae800b1a3d2146314862b0419198619e960f0fc911ee23d8b048853349411b833883c710a49b7853a803705744ee800b82ba0ea411d81e30d42198400580bb017202cc07d80fd0fca085c09188291a761d5c314801b0e71002e33081e302ba1a841d4800b1a75212e16186ab0575002e3ab823b001618a42e187390ca615943ebc5e3058519860f187570476057431786310b863a42229c7d70be1078e33081e31f4605748df845307be212c96a942b0562018411d88510cc2114c08048c99ece4594213918890a302e4424484b8b2a0cfc7ad816307ed198611d815d0752214405d80b901661f9433083030602212c07e8c9b1d324472425c23b10a2198405d81e322f252e445b94112e424de442548bb9d960a24854466182ba2144059823b01721f9405d83a90c5e54d4649833f024639fc180866090a3078c0ae83a9020221443148e990c565c84bc9830113a60cd439c967b1cc521460ae9535275e0cfc73f82c30c6a377472846ff882e10642a986f9802e09aa355c2c306ba0b1a330d11d0349194631a82c288f72a041a38bb288d342a442191de8617583c45d41e383c60574b0f80b901660c2c23485c5103e16fc2b287e50752229c14d87290e620cd41ef825d12fa03f407d8c9310521d040d08317271e0af42f34469817202ccb0f87e5075218bc15195351926097419e81231051078eb2481a9275e04040ae83a909d21aac15296db0b8a18ac1618d5710d106a62e48d2e82bb05740d481e3016602e4b0f95fb054a22dc1cb85bf0b8a03f407d829b0582159443282b704de270c00c84691b8509eea0882a483c759ec0d4c27b017202cc05d80a302ba078c2e285bf0352544427584e92c3e1f8423d89d90536091c065865108a618ac31480fb1926238473f894f030211a42b2886528ea09bc1b8801910a20b02328c0b301721f84a5c8661057a194473f894d094e129418f4651816602e43f086510df24f4c41481432a8119868bc943f2d3e3454662894c88f706a40ae81e309d209ec05980b92c3e1f84a0880bb0b8a16fca88829b0cc211ec229862b0c5203ec6498e7f129e11a42b2886504de006437f82bd10a30adc41583168dff16fc2e2961f0c520a6c73f94110cc213a43f0862b129e159416088c906e2060414d8e7f01461bfc4288b8e9193232c47485e690a335c43bfd1e323de0ff476746ffa8ea238223dc15d053606a4274827b016602e4b0f87e107be11ec73f954b240111eea5c815d053606a40f184e904f602cc05c961f0fc213ac2e280d70ca23e8c37c8d1510ca1f1c9b284b72a810e1e93b929f07fa3c9213dc1a902ba078c27481010c56114c9d78ca125865b6cb0f85c50b7e0a6c1618e7f0c6a253c2b2827b04de003449b9303138a22c20f1c2a502b906a60ae818d8b9206a4697415daa22063444f815d11f63be40ae4191872e27020c6c1e30dfe5c843bf815d070e21449dd80b9016602ec05187532a2213ac0c680fb08f636ac0c887551cca31d41608371160a2a7c5848b711605214605d8753075650fc9db942f27ee0af407e97170b2e53ec9f480190afa239c64d46ff83c605742de85c30dfe0eac35f860904f6268237fc1e32776057473286cb2a2224a446096d8870f59ec0ae4275870e0aea0c6c18d02b9078e011815d82ba1bfc9fb81e32e2e00642cb943f057a) (ReplayFast.packedGroup 6 0x3e3e158863e897f18f425f823e80eb00c403a4f5b8ffa34525f8c4e929ee2fc27aaca4f15ca2c841758a0e9e6b566c51d47fda8561ff21f9d70501ba03841f949df93be13aa4b9d02f20ae100472e47fd8ffa39fc2a4956e889f09f41398e788893545c22441e181f653d20e1c44f12e607820a2c1450fc2070a794cef701da3e3a54ecaa727c22a72311c71d0c4518fe31f82dc9e030b6c4464e8985da3a22299c7fd25a903d607a853295af2b5c5774e95a30a3e9c0768f109d132ac41738aa296a30bb41738b509ccb0a5c1458e72993b2bf464e8a2c9c4b50ac04392ec9bfb00cc01e8e4a9b0742148b582911d451a6612380cb04720b6412c82b10d31360605a80bd005104fe12380cb027d35be0768f549acb133c2454c9d85da2e423fed42b1cfe1ff4b3f82dc991f56f4845918705223aa2631c63f05c130fe2008e8298732e545b9837315752f9696a82672dae016422849df89d2129c1f784dc90cf17ec43347c1926e1d243a78be481b7036c3e0436793be27da0e7cd6506cd070e0e781c3042d30c61108e249817162c3274bf59b2e15e42b7927a97e357c42844ba7aa022c821b5c4cd174e0dac1b486552b292bde2d7936895cf0034b9e49df941e0dcc50140f3815603ca4edc0391e951a9e39887370e761a9a4e9c423235927060e4852292c70a3414c90f492af3c04951925507fe49ea4a9cb1115ea2c5c3e88aa091eb233c28748e1a3be124c8ff48b9953e02ac50247d788262fd22ffc4430bfd1e7e00b8c348ddb0ff479a46858fda1c320bfc75302fe18c232bc75308c5025e04b8962865f1ad42b5890086532734638842711e90bfe1f883f30aa60ca2169c32f05a60bfa301c8e11409118e005802113b5107e268895680c7018c4e984098eae0f7600595f50c590d9e21f8216867701bc112941928d905ee53c834116ad05961b386ec80c7274c03181ab041e0ea42de81ff040e3d6c64e87570d420cec2e1800b00420c1445c881f0bba3ca4318406393a617240058063074a1cd439186cb02ca05ec9fc8a0514be5b641ca806f049230e461883dd084e2fc21eec0a320da093a0bdc72307560e946998c1100363fbc50241658e460e942e4800b02ca4fe45028735074a27046d98fef187d0596391873507560e940058d331822360c6b4801b2db2360437b8a0f00de29aa031c9d31cca018c314895102f605941ca841f0016008431489510d8a102436589df05860c6c2f1822d18c60aec00b809707b9107e3ab800b0042194c3eb88b882f7274c2e1800b004216f403186290b92254446786c50fea102473280a302f636cc0b28371072a07c45828463153d05ee4e98e6500c6028c2e1800b004216f431485c912a2233c36287f508121b2c3ab816506e20e54b2581f1140a2bf420f831b025605ec54f8af7036505ee3cf879d0f2621540bd904e883f002c610882a82cb274c03186c500160084314895108121b2c32b40df82ca037a1eec9532c65018e4e985c30eae002c010863126425c3c40f806326d60f74201c37f2c6d0f761629517060e107a031c9d30b86002c01087570c62207c30185c90d965c3c990917907be39942de85a5215e31d445b8ae7072a323cb2581f1272a44049fc8db315fe2c143a480630d0a3bb473c8e891d2a100c01f82cb07b91a16005802113a617242de8e6507be45e43ab863126421b2c2e1881f2e1e180c8578c7515ce0e5464781f12202018c9fc93950c2e34349bc8c0b21a2562434280311ade0b2c0f44063a7f25a94031800d1bf944067658ff3940a3fbc57e4ae78d9642bcb7a465ba43a48b4210923a80c74fe4b5294b31bfa58ecb20963f00c6137c32d8ae72c5a3fca857c30706fe0c62732d78713a530fe60a8c3f0dee30e232bc6571f85274e14d939d1cca274c44f4ceb884e3bc2047c08f19d54286754908b230e25bc8b245a38446168a84dca0913ee283c3b88a0295d7027c575509183b2516a732d09b273a002c732829b140a0b5c57e8a5f205a01bc848509ba73a002c0518e6505362bf45028a5f161251f458240df81be5a3a606cc0d2029424649289d6a10f249471b432fa3ca0cbc762506fa3c63dec213920ea0db12dc29146a380160084a8b86a327a52b06a8e8ac0a09f29ac52894df14c94116112821f13c1118e57b8462a08712dc25a831ea0834e744d7503f802e1f8a816cf7519fe0b0a802c0bd016a0c2a7fec94b017d3fee00580210fda5b6200dc01b15f93fbe0378a5e91c323844f54ac7958e0d1c7b145e78bce02fa7e1c31926460c7a09fc13f0e25179e04a82b90bcd3efe14382931cf13e8e030830a9ee73b140768f709ed700341fb4f698dee32da7b2d57704813d8e1e68a86834b00640d241ed869a07b412046ed8bc61bb27a6c149063d167673f859c9e7f044c1f248e9847223a44814f378016115a794c45108ad3bfe2ca8c9c9df35c5c0f84ec7889e3ae606f944c8503422c754828d229d07c61408e6503e253b216bc2d7229d380e48f85649b8f577c5ae459d9eb60fc4701859d067d2ba65748a6096d70d041a38b6a95d32ba41a28b14951b165c75c4a779b8e45221a1ca7706862a320d2c017034a25d275bd57b27751c96218872495172a2c2d78a8c91d3177c2f186c085cb082417246738e8257fa336c6730a7e19b21fcc8e907f10f6e02783da999b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c4b64cc78b7e0a9261fc72d0b2e07c2401c49910052bae144965a92bf0a3466f478981ca20a4024965a80f70a4435c817500f5193e2be958c88cf18ec088878910d65af409c866f0e8a05d42334543a4fe1742265c57900620a34120407ba69201ea22cc02f0522346a139cbf708b20fa4ab084cb1a4500168e0914712be442c84f8273239e15d400287b1055243bc8d5930d2011001661f91bb15d6427c8e7857512be442c13987c50f7a20bc12691b3073a33fc21d91ab225600fc2ec8ee905563dbc0028009271e193c27682ff0a86132423a84cf238d30fe57591cf12be442c61f8f6f084246aca0891cd1b4a1ec43de8cc71d8136968e784212356472c84f857512be442c13990ef1a0e4022575d1cf15d6019c7b74aeb92be442c165912b1b4a46ec15e8aea9b4b473c2108da5235526d62c582a90f661d8c3d887bd0af609cc2008cc7245e329a4afc9b5239a451c4af861d239d257e8e7909f136a47344af91b312763b024afce0312be37bc8dd4e03a13e451c4da91cd051615bc8d586fd0f661d8c210967d237646cc3e691c09bdf10947b78da5a892472a4dac9b51ede019c8e74c3f884a473a4dacec10632451c4da8c3f2366013c8e7909f051215d4b2d80e5282246ac4218421092246ec8e581dd086630848018ebd0ab6313a4dac9b5236630fe030859707ee0c6499b82bd1eb526d61fe94112355257e1ce91c0927715bc14885a707fe24ea479c56f05220ffc027921a91a30ffc22c47ed82264cdc7ad45ff89ea021a0e8c1d10bfe391a387c95f1b0630fc87e44578afa1b2c25a84572ed10e6e1cd85170e1d0e6e1cd82290e1f05fc62684ea8e1b1c34656417f82fe0e6c68086852df213aa342d0770ea217042e386848dc35834a4144638052097418641c383864de20bfc17f1b4a118a1c4c7290711118e0b8839b11a21c4222bc7050e02250c70141e5817a4c120e3c3a91ba2018a0bfc00b038e115c1cd817e838f0e6c163846303ca145ca1186070736028c12781c727aa1b04275454fa14e108485841c788c6079428b94230146093c0e981c7016a181c1cd90770dc21b743f1854f042e11444798efe8a9f0384ac541e58c0e1d4c6f7839b20ee1c4438781e50afa1fb42a78595136a1142231c753073641dc95192a107aa1c3c23188c1253d4a8e1cd95ad0e214a860ec8170a53f15f493fd3e900c53d962ba8f64a4b715fc9f44f6b879e0f442a48f6aa4a715fc48c524d90e2085a924c117192516762ce87bea4771d6ca04444f889e4df20abc1572d9d14de11185369bd70e941d4889e98cf002c5d8424b9bd6092c63351bd8af215ec8f449958d3e265211fc579047e1edc435866f2a9a18ec8de523386461dd27b0d1571ec210948a6522d813e30d2915c42124fd489600592252efa2812912c00b2be9488600595dca38b16548e2521b806254ba79bcf3708a919263658648a4330e845ad51fb8e9a168a8fbcb930b462d6a8f9c78317ca107c26e4c79953e31e45854f959c863ed41ff8f94a3e30ff494551d98e8e54628ebcfb324de108c95a51b58bde46d26a8cd51260514062f0850126cd474e2cc937aa3930ffc7c8515ba1163aa48c38f5f22e13e167c29249084a494a839c4251e9d32c600595171186115260dc61d1e4121c62698c1a82cb194c0b287388faf1f5c65845b990e216e2386c72b0e661c32227c44f20e53baeb35915a87db0fb41fb4e65ad8a430a71ece3d1dd5360e7328d82a34345a4939861d24e90836b70838d12a50276228809d23420832486c90d15422b442d78acea38749f479583fd2549341668282a4a37f4b34788928b1ebe43a28d6c7050e020832677ccef272d469611b80610051369636585d090e721cc6d251a18a0a10728cfc087058546661f98e24a3275a84a3a897ca3230ff481e518980664e423e7cb05153e2b6c3e78b06a2c72c448b18bc493a7274c212925ca3033ed4971842724e545fe37b89cca2eb483476783ff23dd45ce2bc965a8ad315bc2b5856921fd3abe4cf8eaea2c716cc2d78bc2a28720a49d7513b962617bc58b5139857a4eba743c2412d523a1a89bc217023e026a89ac82901fd44b630c959e9f7f3efc1108a3495b32be456c82eb14050ade15b82c09f7f310c5404c91a08a324277ad45d0b55399673295c09dd73bd477584251c713a1612b94d2988708946214c87a85a321c16f4c9b9b9a3cd433393c4832f13240cb4bcf8a4a14a42958bce85030a0445dcfbf1175242e1738b428e27242c137426584ca2122334c669143105060a08712952f316484840e385b2038a4b1c1751e2521ce4b18f21051e39f21b2c56f10e50bee13e82fa8137026c1b240158e9e00524dcc5591d0909fe35f827e933708ec4cd49938042002c4c941598e9e05624d2c237137124de49b8a9691ef03f464d4363846e26921b0c36306c1232e39b88ca85f7187417d46498afa19222a7c09511ed0e0e2a783828aaf088c2ab5099875e42641d64d65894e35920a3c147028200a2822c22320891a962aa86a52af5446630682e091c3124cb5e446988d223849035113a9ca098439b830aa21f0bac5144713848e032c38946a78e521a9a886c74b0c3d44062d68f1297cb1e0c9768be4a15f5e645dc4f0184b23c0282bc2591119365e446826e97eb2fd46cb90cd0ad64322827c63b08e9) (ReplayFast.packedGroup 6 0x48c40d38979124e413401e85730146379c6f28de909321bdc65b884d256646e425081270cb2123424588712996133c0608a4515262f5c94282210a6a18041fe885302d63774086876892f3236c92e92ab2572249c82680fd01f61cec4bc4a5b82ea47e239dcde70922126424a92c12566193439d8ca291cf269c291851b09d62ca43a8870311cd269e25a89890e0a1c04594873892f34aac46d925d0ae64ae4493917d209a3c248718289007a09043dc878b1e12039482691f902ea256e0008d84924f379c020891383b2566408cc1192492308246dc04329ce4ae2438c1d310e226c2454cc292f0520fe52d8fa88b4719fc2d141918aaa064236ac17312b51a2e0b9883e8d0f0b6c77e412398863efa071c05901c5026e091809a899b09b42aa82370a9244641334159844a056220fc41f195102de11380b6897f0eac5b8447d82e633a216ac579097d09561388e888323153423e418f847225e20b8c8532712217c1d187a505aa053ca58401b8d160b1c00d800b031e2e540b88abb03222dcc0c3825517222e3c3a7868b14fa028c98f8133171214441144191831e2e5412a86df0036002c5c88b8f0e9e1a2c53e86eb032247da12ac01b0016063c5ca8171157629f45c7822317221d3c3458b8d031209545c4813327be21543ce978f0369095600d800b031e2e540b88abb171a06245c78b910e9e1a2c34382c701464c7c095831e831f22a45b986ef003629f40058b8f04462e443a7868b2d060b1c55d80a30a7617bc42a879d104210bc21683c7080e09545c6851f03121b5430d81b529122444230812b031e2e2212ac4cd0dd6510ca328523095a12ac12a48a9803629f45c782230d165a0c1638abb01465212345c3950d160e5c5ca468b9576006c0058b9114fa086c1b8837f16e64f84454885b0a722e3a2d1c3970d0905c605d817088c7091c065893d12ea2f8a0d4d4df0fa22154153879d124e0b0a00dcb8f03522e4cb44874d00362aec4898b9508c62d6c1ca85a2803706a45c98a2d2d3a0894b44801b01561a2c46d8b7328ba5a445ca8371138e16942e285bf27c619747fd48db834e28b44d381a917261d341bf8a7f28b602a42d18b5a8d17006c0d48b93145a5a24010868b0d221a4c5c58b5b02ce0ea4adf82a5198e57642e288db16e651745ca49a7acf60b1c5ca837f0da31b44a6f45a38b4629f2368d45d16e506a600d9689004206a2231cb9319761b441b884eb00365a240108149192a0c5c4d380a9060659cc53f80bd2a76118c0314cbb8cba199c5c48b4982923252368cb490da21b5cb098b7296932e3c516822529b1244e0bf802291e7088c9bb48bf83b6148a3bbc4d507e51c9635388be8dc700c401d8e5c84eb0b1c13a82c287d728fc5a482e7162509dea6985a12959095618d8f5306a905b662784f50ab61b8c2468e211225016e82d816d207241ac2b9805b1986109c2108f4120a2419424280950fc6399c03b9047009e09541fe906912a2117c2e880e504e22f9cacb4255a0d605b481c805b1ff20946019861d0eee1c9448d416d91e6399c7fc816d07d63d020b6d06920d60944823842502da416a02dce6720d63fe402d8f4104ee41a4317825104aa411a13bc05b1e8241ac13b88f3aace419202dc05b1fad01de21d8f3680b723cc733906b0016330c210905b20a201dc20083fd20d2411c2ca91c519fe52cc02d8d0d1c8e0b0203bccc31ff241ac73382890842414404a905b20ca1f8c242884300ee41a4315873909222ca203bce670c2e24ec03b87cd208d329e0518c34986300fc2b7828b10ba526cb3e491b8ada0a5c1f4930f2cf905b61ce905080ef3f7c0b68f4100ee23ce81c83eb8086539c832416d9fbe05b482d906b04ab095413bc427207109561ce842520a105b6142858b009a00c442e87b10f7a09543dc87790ec2411c47983ff2efe24ec1f58f5f123630c203bc2850b160134018885d0f621ef412a87b30ec61ee43bc856f0802336403b8df904ee1d2c0b64c159c7e47247d44c118c0e190252dc425255522fe45f84e8940312dc54b49cf912e49824dac5c909d5051e0a384ea8e7719344384339a4ea3c8c1fe929c82c7058c19c46398eae32ea278c4b72c650d9625b973885532b5c50041f7958a593c4fd417382e607640fb839720d9071e377906c82e7350c0fb80a3261a18e415e80cb261a092415487b10f8a00fc39180a302e6071c70e8d5f1a520b2c70b85d91af60aac19180090ee907de0e3930d014605cc18c41e583ae10320e3c1e5062a071a0f2d0091afa333c0658c111a6626d4bca41c78626400c80489cf06ca13c439a83a70e5e1cec1d583a51bd607dc34086832dc207640f281c7078a350a1b2c4f101960ea41d28cd11b1e35a46a7858b27ba2814191836514b601bc60a49cfa006382c6f590090e7607dc18a84f101ca032c1d383a501765b841ea8cd1139e329c60a4e0ba01203946be83d50492382c2008c10a013400c39a872f07564c1c36581c70ba1400ead78f6fa902032a785c397072a0e2c5644eff894213aa760d6470afa193440f48f39cce23cc82343db908639bc85283db2165382e0658ccf1822329eaae8ca69c070c1435247f586822952214c5e329661fd446781650851228e9c588a29a3b18ec68e49c9a0ee382a342c685139137be33f87511e1536961a7951699bf)) (q (ReplayFast.packedGroup 6 0x18ec24b8b0e85772e942f78ba085470e8c433429d855e0da410488a28507032c0218ffc84973ac48cb919b231e0cbc7fb4249a442117a10ec4cf00ee0f0c4d98d5d18fd084ea10854d1fa505ce248866c811b176c04640cb82e6032c105c2470535080e10e965114a905ce101820b074a0eac1e2847d02e60e9c39f872f075218b416184c5260e003c0088c97049205cc25c831a84071c8c1d583a5041605cc1d382130406002cb228ca10fe62bcc4be80a30166152c0c382bb05820dc4a3a96a08493082c0b983ab074a092c12483c528f23282124c2491edd092e4e88249a84605ca105cd330492082c6a2824b1a9205cc9838c8d0d5a032c66487230af2262c3d887b7020e21ac68e8d3f0d665cdc698424b8416351436582498196091c14d8dea841705cc0658247074e080c10583a50b4a0a0c1248d3104960a8c188829d1a6a1fa4b70867f1bd50a8e2d282491a62092c64686b31a7e35242b586b51a3a223c3dd86b91991092e065824706260a742b6424982e609241ea80cb06460a0c2d282470752352460b86b5053a2bc2124c0cb0646323406582830b4a091c1d482a30a8e30220b9c249014605ca124c249074e0eacb1b824a8adb305c6f5424f809a00cc2b6858b080216e20b9c173049d24a637b8db2924f19347e9473582ea1c221e1c4b509c63cdc2208077096a133c26b84d5124e0f0cac086cb0e6a572421c96f708bd1cd625a87351a0231fa493d1ad18d9244e2cb8eb691b708dc40f86090d4a1dba41fc4cf042120ee35a829917ed1b660ba89328913133c24440af81da02ba34bd2251415196630e8b12811b0eec04693b88c03013c2c7827d0d2d174e250816c89131284244801f2e99119e23384708abb2e9c58b448d806a00bc01e8e38846b12342ae82e9143608d4508455d944e08d4525448d96a20b9c176848c89ef2d1458582e71475136e8c88e5c88a715c4229867089871b8c7e7802f1cf1126e7ba8e3d02ea304a246cae11656520c42b88950e9a56ec349972b29e10f8e11196b486c31d2c2ae41a183ba074a0adc86b116904d6003815b026a06841ce92cd258e24a41e741a1a536038c94a415b800e119409ac135073a4d2a09ac4b32599038e49484a9260a003c0088dc2809315d40ad400781c6108421280071f1a20fc1f186590bae01249868f3c809312cc61782f929ce119479b854b0a9a39147de800f00223ec4218848d277e220c27684c9099e1ec47cb92ed0ec2202c027841107ce023471982bb06c20b1a003c0070172001c01586590aea038c210840f24ca4cec3da8877009249ec2eb81352446268cb92413581c6103c21083e303ba0af4899808d000e00ac32c857524ca010481a933b0f6a21dc3db886b0f62202c024927b0ba612444bc404981c610842078d83081e038c210813524da19641f18007008240d47799265005615d42eb84b50092068429186ef13463d920d0c1a713a61b6209ac0e308420f8c207800724ca004425a80490492401c27b8600809302e4003c0e30842103c46d927b24ca09241f18007009240d426181190299012600386590aea038c210840f1de600c499d87b510ee1ee43bc87b11016236c93d926507c612d40e989890a3604d483b8701034212d477989d30091068605f807f0ba50126779824901ca03f46c180750092013c0d0925109b6138a003c6590aea038c210840f1de600c499d88db07c6076481a916b1de61ee43c58913034e0a243dc87791b6236b44e993290db2001c085810d093601d441d80ef01d61da2489c1a713a604da46dc0e30842103c1f186591de6236c0d381dd24464e7c37b87b70ff60de246dc0e3084219641f1840f24ca236c81a89131de615d444187b90f16249c0728d8312b6274e0ba91e492f31964071842107c615d44bc492781c6108420788db206a196444187b710d60f8c93289130aea249c4bcc4a124da22a4b5e84ed180d249e44187b1017e01fc3da8877101615d42e9c5d70a46146c37784ed0be2174c20849138aea175c24893f11226148c28d86ef09da13e444187b10f6a202c43b85f10c2e249c22d80bf086201fc20849278492324c26984e292273bcc2eb81dd24464e7c3da88772e4a185c05d845e91b7038c210840f24ca092448983e290e30464aff473b851a557a207d44907c719642ba822f01c6109421085d7077649cc7da804328f24c3424884a30972564c83092d925ca00ec44188a90c761ec420787af105e1d7c238804909920f8c6a8929a8e13557c0038d848cb343d407184212192038c212842128923d4461740e3a1c647e40718fa12572274c259930d185e4134a7384650a9a3c240ba801125664efc2679285009e04f48be41358e0a148a071d2ab2572379c4bc80e3026a4b0425a89890e02180679b8c1108bd04d695588db24ba4ae4493904d0c0248c409a90e28c034ae4955897901c6249c8268de721c63cdc22f95350c0e1c0c473851f094213b445492b283a71c244c4413597d21edc43584990dee4ce433692b30d5a3bfa071c8db24ba4ae40e981a712f24aac493904d007a180496084b51e1219641e484950e764acc32690e317d21ec43dc87610f16038c9df810923f205d409a40e3a5723c240ee84c9099e4a1402783e726a210c488d80e30581196678492b9096a296c43d460191b6497495c92ab03ba) (q (ReplayFast.packedGroup 6 0xe2033c491167200e45d28c291e6e30c40338da3092e326401c8f37182e10fc21e84e311ce076c83b8243013e0512121c1db279d019e2938525182e13d41f085ff087e146428d80672c0234841218b8703aa0d446c44c31884e00e2612c52b0a523092614cba50072109c6d44c17884a109c6cc4c118a5633b460b933e974b124459c80390a564c345d28c1119da32cc4418c17884a1ec46f08761073a508c6e58e1507d230ca608c461261a30bca1180e329ce153400893bf099e30a460b8c10985310946034c178a56220c21287b11bd236fcbd48c22974b00e459c8491261a14a460b84971c0a339ca11888329ce382421287b1174a377c3b0839d183755846e24c1788ca32ba608c425194900e601c8db51822124470c8cf50a5630bca1194e708ca15347118011187638349df85a7099e1ec4bd48dd2982300e46da85290a4a30446e98e1909662f4c23284cf1c1930466088e23007236d470c852509662ef41ff8c3a982300e46da857f185e38625e7c4cf08762f3a01cc0391ba6108c03b8dec807300e41fe8c3a807300e459c8423264a37b47068e190a4e1494605c4f5178130266df80e31b95301e6708ced01c6339a5fbcd212e8a36625f4cdb107fe30625d3c5290a4a4c94b9f8bbe974b01446154ba3894631ba5d0c4a31be91c8e2678722971b0fec67e4b8b960a0b9c59f4b399c5633e459c8d4a96ef14ac294804f07fa0f9a59cce01167236e42108df1188215d440980771bad2dc6144824096733104018857516723204a088e2705224d1470094111c4e14ac29385290ec2202c41783e91bae0e746f894790bae104424880091c3e11bc2548e1096732dc47139423260e124402d8b3918825b9c6a54b719882380429585a70f621d841f484251bae0e746f84b398f6220bcb968e110952387a409c03f0a5614a4144804f07fa090440983e693bf18746184151a5da09bc02c805d02a2277a4d4c75128560acca69836313512c560058f7c9363017412e89b0961f50148664b01800e4b4a196c32d0e8a4c622ddc6b50b7632f2578cd9d05850ed658083b505920aea570cb392f0e13aa549ca910c6102de05b928c94b73c8c60d8eac9497047c18d42bb9a06292ca8f8b9f16725a0c55f82bb0c2650aca2b82a716ea296c3e88ba48577340c52596830576296e1cb8dee8577340c525951f2d06002c79b82bb0a464b3a16ec0d504ae1f4c66e82dc9497540c5d14a4587d2013c6854a2790ba3a1a374c5a7006246ba0cac16f02ea06520b6cf3704861ba2065c0cb02d9269e06589a691cf032c47345d38196174a08cc0cb023110a60658428942f032cae449d3819636420e8c0cb03a1025e065809688af032c22b4649819619221f6c0cb07d919ce065867293a3032c8f94165819605924e0c0cb1a0926c60659136828b032c0a249ad8196270220fc0cb083d073e06581ce934b032c4d8458181961602247c0cb091d267e0658ca8834b032c0d248e9819623a24c3c0cb1b29047e065811e8393032c0e440b7819602da4bcc0cb1c8d177606585dc882f032c20b4975819626b2381c0cb0e0523de06588f692b7032c61e495581962dda4a8c0cb1925253e06589749297032c4d24439819610e24a3c0cb12a920ae065882a8487032c12149438196253a49ec0cb129524ce06589469263032c4a1492d819624f248fc0cb1b192436065891e8c83032c32046538196194a456c0cb11591b0606586c08e83032c3a0473981961ce210bc0cb042d23d6065924c8dbf032c3a986df123d23660078c3480bf032c0df8e070396017a46bc22b0eb9231e06582db11b11f06bc997688d5f1abc6de8afc8d5f231c5038afd162a2c4c58b91630f82149448694df10a6215443e88d715ea0e7c36b83732a861bec357912c91af24c449693a106fa056456e48c7aa062bf2451c21f29be4e0cbcf48a1844251fa2cfc95722fe0e32132c59f04c9223e4c38b0a90e33abc4cf8afc90cf032c4a846e58e621b923f9c0cb10e11fa610d95b88f03389479b46d3801e1b4a3b2c56f1815066e1bf80d50d7e066a39fc13f2ce51b4e00f8f8e8cf7415c46b45a9a8563cda29bc38b213105e60bc85aa860f537c42b88950bf6216c42985250e960d143f5869302aa56eca67954926120a8c29b858b0b521b4c3c042b786fe0b1c53f82b70aca19ec183932d28b60c72397c0cb0ea6231c316425f86fe097a391c43b05fd1ba6124845087d709c41f582ed142d1ace2508ebc8c6b082421f88f48bb7181ca568ec687530ea481385db0a8e40721d4d025204640a431a90290752408435984251e611ace2ed944920390ea672a8fc70bb640741ce83a88c6b18747f445db9caa0eae1d58fc68adb534c22e447d80c60f121d5c0cb08fa40a47f48a7f05820a2481183ab203e0ff4421842109224084812863508be1f8c608447d9fd23954160847d203a3f1c814857301ca0a24811856d0b730ff4b2e456da03e108467f902088fb11f481385478afe504c163447da05211f40729023073a407c7e38f5f1ca90eae81483ab203a0e7423ed021084a3cc4a249024875740a421080772041087626f821c875324ec80f43a788f251021b7c6831e99097e83b86a107ca26fcb04825f0d0219dc374419b855e0b8416e82590e661d940cd836e874b550c0db88a102561fc474b831a86d3) (ReplayFast.packedGroup 6 0x303a1c9c83910621eec4068243984a2ddc6028243186e0fec0c54243807215f436593e918762ffc138803f2d51019e1218f370726019c1218039095210f44d340af89a21ce2033c3e9213a12b425785130a2a0fa412180af078e019c01c85250846109c6f68cbf087613d46e9976b177a0fec3248e22895f02bc01c85270a4a2f041e4976e895b3cdc12144a980ce02bc21184271bd912065f6841a87d300e418a82c687c3177420d4393815e019c2138e188487019c05784271bfd02be01c86b1048500b601680ae8487090c6d4436b89aa1ce2121c2431b690cc62be862b0d8224342e7424384863cdc6cf424380ce305c6cf8039087a12d4ac084390e0237520c5ccfd01b630da033c03900ce311c0c583d518c107be32381150c89062e01c8c6b18f631cc2108c6900ce311c25e85251e6e062c9a98315087a0f243648b8f2806269a033cc7300ce12d401c406780ce31ca04cc6b10071019e01c806705f23182033c067092a31bc01c864d18f61084634809909ea356400f851909a21c144c3406780ce318463d842118d2062e63580390a4e149479b8bd509f6560421e8438828b0f0c01c406785f200e62958527167200e4033818b028a311c0f79423189631dc5f985a70f621d8441783e918ca0f441e7800d0a920fdcbc184cf18dd07be01c818b00ce2e8c01c818b028a311c59c85270485062e033833100ce5044a2494790946062c7028b392e6a20e43dd97491c29062e0339449028a32cc033947900ce2ce429384a92e850516986806681b714ac294818a80cf036c6d481ef06d6036c0338b39092638647028ced273e1ec43b08b77084205120f7c0db03de0dac6768b391c324e7c3d89471105e0ff46e5973500ce386470284210e4637821b5c0db186507be06d8da8828b37845e78dca812702540498bf681b72ce40f78db5028a0dac0ee8d890dee41dc0338351193214ac29385290a4a02d405e839317a22f845ee85130fc22f5c4d2849701b6120c6d143938a4e149428a839317590dae0f78067028a0d4464c8b391b6a15c4293836b183233541f085230dde12043d887b5105e21dcbc18da3019636642eb85f10c2e02e422f448183de2ce44c582891a710f860f78067028a0d4464c8b3919aa149c25088a91b450dae0f78067028a0d4464c8b390a4e0dac2508da32f0620e43dd888319a90dae03385230dde07bc0a28b391b6a15c4295852706d636642eb83e100fe104440588750166268c2f843e180ce148c28d81ef028a0d4464c8b390a4a02fc07e80fb27462e7c24b8da309f223d424084e286d7019c0a2848511cd07be0a2806703de0d460ec84b70fe507be0a2806706a20f8403b81ef17f20ff464f41ef9672149c24c81ef06d60ff461584a991522ffa1b5c06700ee2ce4293836b1152336a1f0c14506a22ce429383e10842308c65283fd093236fc2548ddf11523382254c5290a4a12842678bd287c3019c1a88f371672149c65f8c3b07fa10046e98e23088611042ca94b3134a239c2508e0d2f0620e43dd888319e90d460338b390a5214941a8932507c20dac03b8bbf174e133c2108e0c87c32ce41a8932500ce0f8425485d3195d12a624c880303de12a440043e196720d4499283e10932200cba98801094212a63b08b7718550f8665f842119490dae59c8c9f1b8a374c24c81ef084236fa1a8c033007a2fe20a2c03918c20514623803918f62ce424c842118d2149c0f78c6f048722a462541ef8a4e149425084f517a9051601c8c7b189607bc6378145084231a20a2c4ad09ea33940a241ef807e00e463d8b390926090a0a2c03918ba12b4293852509ea17fc1f08c5306d6315c1a88b8680cf00e459c8c6b1bee05140f78df500ce367c24c910519550cc6248947883df124ca248d9e828b37dc01c8c6b167205146cf81ef1bea5cd441c87bb28f21304655888319c507be6fb803918d605146cf804309520f420a2cdf7167237fc01c8c6b19c607bc6fa8331028a10846ed8c4f0ab6308435943318842376c0fcc4f5271e122430741ef807e090a0a2c1a703b207746558d8b0dee21346ad84a107c210846ed4067967200e4635804300ce32ac1e8852719c622a45d04067897611940fc8df4807300e46fb80391bfe019c2138d9e80cf019c6fa80e3084a376a033c4271b3e24ac6fb40398072109c59c8039028a2e9403381ef094630420fcc4af2df507be230852b1a0e038c2548c07194a508c1e783d1110637a42a68c2300221ec49df876107d2133c6044067974a05140338b3903de377cb9a88390f7637846838ca5110633820f7cba5028a019c01c8b390a4e0e740fc81ef06621a9c38c8e0519da22a4ba047198a5214942898511148d1a9e79b893506621a9cb9a88390f7612cc25d8ced110632ca353c4df1b8a309468782370e3238242bf85970d4e233c2e584b310a2142a38cc5292ac230aa198c529284611947048c1b185507be29385290a4a2f641ce81ee83f3205440887bb0ece5cd46038e051106341c65741ef8f7e149c2928bd517822dbc26f8bdf152a1c840fc81ef102a20443dd8767222a5cd467341f98966372a0f7c34503de07e438c8529184a22cc19895610f2d291e5ee8ad30bde02ac5ed800b148d2e9659c8cd50072019c0a28d99174a368c6d480a30bfe0b0a5d2c03704870124b9a4145884a)))) (q (q (ReplayFast.packedGroup 6 0x11a428983ab26ea38fc72e841909da5e0a289c4911c364abc02d8419022213b4289846f1a1a146a1d5c86b07b2169431d88b50a1e3ce482483ab083207742768d0d08da146e26495588a1f00fc66f446989424a9c2348fa48a0700fc9648f1520b2337c96b44a78b7e112ca5985c9082e2a4c3a9875b1522108c8bc89b5001643b421090dd094235c4234c4190a26343427e93bc8833025428f8419088e2692225c4230896434420b85c915220f7c4da84a109d235e4aa59771040e07fc10789c1084650b498e84a71395112e21180630b92105c549875b0036108c4da84b5094209c412b95a108d1105e21189b5096a12dc20b96a50895105e21183df136a12d428187530eaa4c8420b948a8a0716fc21189b50a064c843ad8607296645e4250800b09fa143c57880872915145605e80468a1f002c25091792966181c990875b0a3e13f628997732ec608b427e82168a0716fc21194b300164ef4b1d85031a1a2322281c9a503920b1a280c021116d13e67bc80ed22a1107e20f899f128e2614268850289c335bc84a44c3822218ec260d54f08e1108e26086290c56002c2e285bf098a0044a0880210586130c32984af084615942f1873889871ac4983831a8983559ca08930704e24bac74a8617230a43a473a82f4895f1aac41544a78b8a17242df82710c2e025c73f8f3709d613a426184a7129a16741f4820703fe15d449682c903d1129e27584a129ee4e3c21b41cd87fa257c9494147a1b2432c1fe8e80812f17242e285bf0016008427584e9094e12f49ce80970082050411681470286070444c8d0d1b2d07060a18041061e29fc1608ccd1e02016602c89b0828f010412e8167266e24f44cd409789d6129c274935300420b1c1618097045a50040a5814306fe3c041379517131a069204bc1c1039a051c4a7809705624f0c1374147838207344a78146895b0b0c2df857d198a4d7c4588a910c5624c49e942058a7a0812254c6cb0ac234dc5a78456890f242c58440df81be3cda211c33505350fa696490ed240a4164933895f1e2909e60058021103d065616482790c19000e00181948547000c1514171800605c21f0c00312ed0f5e00187a88727000c3d341fb800607ea150c0030ed108e600187a48423000c43141ef933619820e8c2d9129507164a7826c8333110c10b418b8c121a94b6b8062828b1d3cae195da824b3ea430e8faa81b70664a25850f0a260842057c8cf2966269428f4099934a3432049d2bd256255f4825407b8afa24c42b24067838a074201cc62b238a10ec00b976509aa0f82001c00300720514033403980f600e436595811bed019e03d8003007215f42ca86cb0b96002c0108067024a18ac31489310aca024c4c688cf238a384c00685e6812701ec00180390afa165436585cb0016149c2928bc1152a29240378c328007000c03d80390d9656046e5407b8006019c01c807b012654ec6c94093800601ec6e78dc101b6019c01c8dcb096a0d4464f80931b8a032c057407b847237ec06d80991b3e1004671856f1aea323c033803903de37d44938243195604240ba807b265203940c541ef812632ac1f486fd2ac607ba11cc1451c2a0e4c0a2823901b614ac2008291054237842108e18854310ec3e682a116190e4e0a28cec8487129441f4239813205146d44125828a00e432684a5099e20fc5e7848700320494a1b8d7707ed036e6138003183e051461940af9b7e10846e94093892a5cc445740038072090c0498003094a036c2be86cb0c9208e41fe80af186508e604c824301b600e400184a50c921b2c2be8da9015f00e4252864d00ce068479b87010e0a138483b80ae81b7036c049418b834e308206dc0db07f60ff461b40db81322fa2049c0930007000c67380991b4635042bd88131855024e04c818b0486306406d880f103a36d43b0886d0072129432685290a4a34e402b8db10afa19240498d992e8a36a46908f370e021c1411c8bbf015f2294057409380ce140401c84a5048602640c58c1901b6203c40e806701961d844368db51a72015c6d8864901260e4c84b869500350e4e01c824300ce121421c80990316306406d876110da36d402b8db10afa0e4c2cb862b0b950e4e01c824300ce121404c818b1832036c40a877b094a107c08e8c991ada0a4c60e418b807212941c984eb00721b2c6bf818b186e20543dd83d70526351a1ebc6fd19e10e4e1c98b8d102a1eec01c84a50486019c2d38ced019633842108cf4872700e4252824300ce30cc0658c23084230ea121cc27000637d404c8d9f0a4e14941fe8dff0842376c6058df68007019c00180431a5a00e2001c0030072090c64c84bd0725090e1218003022230646da8d6d02ea33542ba873a8487000c2488393048604446d483d718322054408802f0f761d9c322853f267633521ebc0390a523064ab08db10d9656021c9c003072607bc418880d183200e429495612b0e36c21c9c0390626354a121c06700720f5c64c4003800612542488243072607ba121c24316ee20543dd84230952169c64244a980ce12a401c43e987d200e2211c0670072108c254c4a906a20fa2254c03906263582211c0392b0e32e21f4c3131ab5090e0338c2717f20d4461940038006200440487610f76090a001c0390a4e14a41c9972d03de11bc23680030a7e0f2c1fe8bf90626) (ReplayFast.packedGroup 6 0x20d43848349026e042c0c180ef01d60a843cd80050bd602bc0dc40059eca15142ea867129860012179c05505e60e5c32b42f380aa108c4da849105e615d486342f380aa108c8f180550846431c2e485c511da026402a842304e23bc493581750ee5051e02a842322d104e602a8423218d02beb9292768133108c03f80552065025e4ad84ea80ff108c04b806280ab108c2e285c90b7e09c430b89b5096e12d467783ab0c5618a402a80af00fe3fac72b803104821ed43ea809918260bcc799409980fe108c4da84b7015e015425a805b206e1284818863b0922395c018827119de002c1d582410f6e21ac45a901d0f621ef47f586171e6e18a431585c50b7e008404c82bd03ba40ac7f0942b1a1a17643008f651fb21bbc137851f119e1f5c39c407f80aa00ec1d5861704e2108c4da8491094212d40578f370c5233bc2e285bf0016008409c927d24e2044403f817d24be02642eb84511eca18d4377852e80ff02bc21189b5094212d409c927102220ef493e827109220eac02a86170b9212dc01d8cef0482051c3d8882f082e1ed43ea8f37045e18a431585c50b7e002c0108077087e4954027875f00fe1f8c39c8419078213b420983e708e5106630b8f2905e904e61388423136a124425084b50756015405786170b9212dc01d8cef0482051c3d8882f082e1ed43ea87b90f1618a431585c50b7e04e423384191f120bce07682f3059213a435182c288330eac30b82710b92108c4da8491094212d402a80af1e6e00ec67782410f721e2c3d8882f0272119c21f926f0c5218ac2e2800b00421062233c423015e26d4250926f096a0eac02a827119de09043da88770c2e3cdc31485c50b7e002c01092590bae10947b297251f121bbc90f809903ba114410489c4828f1ee43c587b1105e00ec8b7813922cd02be02a8271136a12dc1d580af0922210c0a3807719ae119c21386ed1c5d119e4da84b7015e09c402a849100160eac421814700ee335c79b843f007e18a431585c50b92008430b8419812a1f8c39c84670781051e4da849104e2015421184b7015e051c04c8c12828f210c0a3842119ad051e72d83fd207502be02a89b5096a12442118271108602bc0a3817d0132470c210928707fa3c320a3c9b50922128425a83ab00aa00fc138800b0846210c79b86fd015e051c3d8882f0c5218ac2e285c90b7e008430b8077087e470c2138c2d012a1f8c39c83c109da104c47783e78c6e15921e0c09504e210742ea8f650dde147c55e89a4828f3c7c97083fd08424a6421d92b6815f01541388423136a124425083ab0dfa1ee43c587b1105e3cdc01f86290c56171409c8147087602648eb8421084e3e7204cc3ab1e6e110c2df86290c5617140058021015e02620a3c03f0dfa1ec441787b90f1604e4421814707820ff478284211e390f0694b84212501051e01f86fd0f6220bc3dc878b02721ed443b88430016008430b814707fa4a5c2138f93012a1f8c39c846726ce17547b297250dde24849144147807e1bf43d8882f0f721e2c09c87b510ee002c01086171e3a109c72080950fc61ce439285d5126a3d94b9286ef12423b7a09cc63b11de346c99984ed191501561d58423136a12d425084b70922015484290931f82425484681110272108484441399cda421403b8d2b0db2420a02ac3ab0c5218ac21189b5096a33bc25b84910b8a17242df813900ee3cdc2188055028e3f2c725804f00660f9a0a3c5bf0b92171421189b5075618ac314813900aa3cdc2188077096a33bc250849104e200f41e0814721a639ec02783e787fa0f2c40087612a9e0f9a0a3c14708310f0601e8b0f1d06436c1e588090ef630748594147807a3cdc03b8cef0016008430b88330ece20bc41b8877100a22241e58b0f028e18ec99c8427078242dc7a382bd03ba025483e87e30bb21ce42f886ef0a3e119e209872487830edc00580210c2e0ff47188e71012a0af40ee87e31cd650ac6868739046617643d585f10b1e1bbc734851f0fae1c4a02ac4b5094212dc2488271001639cc7e490c5219a044402a8f4501da119c1e0883888cf5e04276919e8783185c3ec82f480ab01dc79b843f04e213a404a87e30e7242fc21884c907822b0426c907b2856269402a8d0d0e2641c209cc3ab0c5218ac21189b5096a33bc25084b7092217142e485bf0016008430b8f4902723f2486290cd2196430431d81110bae13a42648471106621dc2f897250dde42d415e81dd119613fa09cc3ab08463d24314862b136a12d467784a1096e12442e285c90b7e04e42108e7721be439c7e6846709d1026604c8f3688cf00bc79b800b004213244b68767100a0f2c1fe90cf088602be26a87390e5e02ba09cc423136a12d467784a1096e12447ea90f31d0200f4088846710721d9c3c687d9100a0f2c234806f027111a613895a688cf26d425b8fd5094243cc25a90ff0b921066aa7896c813352cc22180992ab10eae21183ab21860eac4da84b708461064225c0312d5510661d58423136a12d493485c9084626d424884b7094212d41d5827119de09043d8882f082e112c1ec902f04e209043d8882f0f6e1694930863b0222119a20bce571dde130c77b43ab8b7e112ca5983d90b92105c54987530eb62a442119179136a12d467784a1096e1244138800b0b4a129c37e87b10f6e20bc2818421084e)) (q (ReplayFast.packedGroup 6 0x3f9c30e8251123632b4218848085e712a415bc00506610996601805a8457124432e822b04ca404c80a80e3201e1094a3c8f2e84cb1244232422b8922402c80d8c0d084e1084797900f019640420a2c1330289072e2d295c4813b082404e40db80821d048d240bd817a073415240bd839a002c0108d2f039602f40e69535200a59ca05ed4bb03960734b7b96132a6a002c115872d25aa0e6c1ca967314fe1cfc16080bd2c9a198418f951718ea0994316830317da23e44118743024611ec06d84510a76214c42391288457072c130800b00420e5416082b11c0e0c5c1818d812ce5074696786f725a1073600281d1072a08ac0e6929f063d09a698b8b0a83a30c941158005039a018c2cb839b04d20ce41798261056e0ac428a81d0856f1d5c49c82b722f10bce350800505e6244a19cc2690b8600140e680630016008440f830511b50c962e181cd00c6002c010839b03fe09a468f8e9105e71a842e187570b2e002c0108939119e45e40b282b7811e5a02134c5c30eae08ac00281cd00c6165c005802104d21dbc54682b3072a25d42b2422b839a1cfc03141cda60e559ca08909c839736f444f41c1ada62c120b1c25d02c506fe1928b42833352dc1c94193800a18ba0c8c8c110cd05465c58a348273453c7548ff122ca257c8c14137827a03f4005813701220a6c2e883b30b9a08542c380fb090a028cb5d81390e661cdc05d80b901663cdc309844102a2006cb508dc912fa5adca3688550f3a06446a695e1037606041da812b12a21f84247847f0a19064614d8371058231d4641830b0efe0e1c494833882a304f479b8613017603f40058091053617441d985a503e21f3a09ec0912d764b0c9d78f37142e247c11582c705860dfc153829b03e231e45824091a92a04f4a1882370272164479b860b087a02449d781512b7e234c72841518f3e09ba0a3c30f058d024611b80fd012225444a7895502be20a2048c0fd1e6e182c21e9683027a04dca1882370b221cdc10380910172229c1378019028e2b9c0e0831906fe23dc11b815106a206444694147826e5aec39593932d06060405185f30b4a0c7c1bf964b028e2b0c5da8c67031b17bc4838b78828f0dc4a3a8147263617bc785414780162b1209ed683292a002c2e6859104d6005c09e80fd186904f600585d10b2209ac00b805d2dae52944ac951f2c96173430a800d01ae50c4b5d81390be6169407f846301460b040c08371232604f4a3a96b5158904f60058b8f22ee2ed42f78bb0827350442bf8737001643ac9d781390586177c4344139801643aca08854706fe0a6c34382c2826f002c2b04129802e3e8a085c4151e6d023e0c6800b004234bc0478f36812f11449768eb8811f025c314808f2822170c4dc87570016008443386c5119e01fc7128451041208042c0806281df09845f140df8d9e26cc3508dd0812f025c98680df039606fc03181131cfe135c0cc40df812e4c343f984df0226018a04bc0970eae002c26f8249022618b4057d41100c5025e0059479015e006461096df2a8a1d5c00c80970e72002c0108011032626e41cd862d2966170caad88cf00c604a40b28532815f02bca3c875700160084b6f80970e72037c00285bd0b864ef4aac94b300c62744214853281bf1d5c05796df0c5902be03080df09c5025e398869f07d901fe39c88cf130d0156b3086bc8073153c85140058b92108c02a8039095a025c002805521ed001604b85c900fe03bc548842300c600e400280550b8a16fc00585731cfa3f448568175267a43a431587cd015e435487883fd2d95025e03f8271000a1bf43dc8779007e108c0318055012e418c791920f12be05d496d846b0672348c94e409780fe09c4002842300c6015421089b50922210c04b8bfd20aa1f348254097800a09c403f85c901de2a4401c85bf0af61bf43da8877012e26d424880550846018c21085c511da210c08587b1105e028c00580212dd2044444981a7043613a426488ff08de190c0c48891109e211c15b939d0f46214c0dc85352cd9042e958905d1e32482496287cd0399025e00580210c2e025a077c07f0072001402a85c50b9216fc138800b0042185c847857b0dfa1ed443b8ead232a3fd48a9895f231a23b476080978dde1d4c03d85d50be100e6211803900aa17248478a910b8a16fc0058021267a43a4315807f012e15945af85dc81334af403b92d0807301fc02a84230b9200e426384ea8073001413880ef108601542e480391e220ff427484cf251500e6002827101de00e4421842100aa17142e485bf0016008431586291266159427484cf09a2177404c40ef8b922f9a04ccf0707fa4a0a01cc055007201fc83140398b9213ac00282710922210c02a84230256131c01c84cf067100e62e484e8800b01542118005198a108c02a800526be22c401c8099218e3bc47c5924f009e04f40ba906e800b0154211800524e902be01088ed094a0e6c610841e800b015421191e300aa108c86380af08460bcc0a385c91522026409580550b8a16fc0058021000a2594931831b0c56049c20f40058132185c138842300aa0bcc67790ef1de205d43dc878b028e028c2e285bf000a3464088926a815f108c1798cef028e028c04c812b00aa17142df82710c2e124426381391de2001687787b510ee1edc3f7886b0f721e2c01d81751a32) (q (ReplayFast.packedGroup 6 0x4c1c0f68217049645cc02791db1086124c8f591ef02da47b2125c0050b2e52cc983823388be3eea10bc23703fe083c02e82710386165c11594b3260e07b4076821713ae3eec1a88237022e01740208029012a4c1c2c9421781da085c7b891df06a2478a10bc0ed01ca210c2488493016a0b5c7bd816d09f107b68598ed523d22e648fa91bd108616e42488bab016b19cc05a8e06838709c42cb90831d3e083c0ff822b29664c1c8ac938722964524b51804f1086596c24980e522a645440b6914e83632d3c7bf419d8b2e08aa0c4c57d118e19d40ca82e0826b00fc6fe40e1807a00ec9e040b78aa6152c1f3408da82215fc1e99303001e0044009808d0d620624314862b01c2001416382c3016e04d44dc88cf0f0104d6070873127d20b8c107833f095e0c6a070c867121a0f9a05bd1b110ce2602046c57f2822117c79b80d7011a173448c88eb11b24c0a046c08d0b82117c09b8f370afe4c0c009800f001a02dc1fb88c300ff1b34362807e816f5cbc046c57f2e0100d60ba86ad04e200d40f64067a89202340218d2d282200b498694792826128c2a58067016e1cc439996f71366117c5f8974b072a070a05bc5071c265d2a033c02d2822010c696808d261a51e425194130a964d9c03388df0c5e54d41248f3708a2024e10795ea80cf117c033408da82200b4005944904f61cb4046920f22ea454c32c920c811b09eca0894130aa21534a3c84a328924c340218d2d014600b405d80b3012603ec79b808d2a0654ac005872d016226cc03e850b13225b840c08207033a597c7bf80ef2326361c57e40b1a23a227a046d4130aa2152c9b38e2511861cac6b188dd27260c7c39682a50016010c051889f16ba0c6c04683010162092c6e4888f12fa476457940b18bde157420740998a16142439980952eaa2572049c0e5237d023605887e512f101a600392e280cf415490092c51e224b3419792d0800308bc017933b0f621ee43af878b00d20002016c067005a0234a2492ce811b024c01694130ace51e4248944903124c3403386b1073a026415e82a512d202dc31d80e121f63f5474090e5210241e4088802f04660232070c6b100ce0624016930d289251e4248809301320af41528969016e3a3c79184190062419c7fb8fe5042e3f7205bce8f1e5643fc974919b2282449c018821681334b9c79190f70c7600c404c8a271a361ec41d5882f0222105a04cc29125c5024e04c8067005a512496d402d83124c3404c8067026a539c259800d079e119448485491f6643cc82f92df1e3a52cc1fb85a709aa1ee43be80b70c0e03841ce844301264ad49208083036200b48c740e18c66190205bc067013204d425994e7001a003c009846512120f3c2a5854907ee094407086132592117c05b88e684a309d44308522842f0134165876483131054a1141358132019c3588fb721ee4b9c96d84650c76124425d841520c64b8c0888135099211c441c87bb0b4e3c8a09ac111077a43dc01b822f0226448c7458f23009a262c3d8882f0e7a1d7cbc1913f010613b404392ba8133133c2518f6a80cf019c04c9479058d0266033947908ca24241e7854907a200341fb84cf09aa52cc09a8fa5084a4a9cb9d8445013104d6033947908ca24241e7854907a200341fb84cf09aa52cc221844101330264049c7031359019e35884b3026a43e42598135083e175c20a90f5094643c431d8491211e187403390bb0dee114a033c4b3026a423c8748f370882110c73e841521ea024ca0985492966019c10b81fd05060af407282a520fe25a417d9074826b024ca0985492966105425984bb0946124435881351e6e110c220818900ce085c0fe8283057a0394152896904a24b6478c918d227a0bec88f42518d62124425184bb0966105404994130a9252cc09a81891e6e110c2208217057a019c0fe8283054a25a40728251083241847308ff51fc60bec7ed4217a966019c4a8821708be5df411644198076044431d88832aa61ec4356882f0981094602d8f2525ca0444689825083131ac425d831e826b4b14a09856701460f6437192cd1e224b4482a82910482116431d811111261ec43db86f72abe086c417886b2f0611c468e81892a6657340dc40938966128c04980999f5e4b14212839d2561024e35883d9082a04d425d84b3092210642128099083e024c788839d1e0d024e31d8491122e1ab421284b30976128c2d387b1105e553c049441fa1d20e748704093812611c41ce811120a910669758f3b1f723d3c088863b0092105e1799552882b15fc2ca84c507ce003426f955882bf057c8a143ed92fa4fb4b5043e78b9e00142e543c180865a1a1d9d4ad08910eae1d486f720c50e86089829a86bf0d7c6dd4393941227dc50781a914050d6615e94c883f7061c0fd87f706b10e1e1d0839f16ad0d260d2826c867315bc6d0433194d617bc53343259e7240bc213905885e72fac2384251a4223b54ab39215216612cca738c2f08ca00442a685a724164efc3d884c9099e1d84ab091f4834340640d0900b04a240540d0900b084a403c071892b2025068680c8e53034210848078fe71f8a4044144884307fa01dc80642658b2a08aa128d01528923cba115c64f000a36aa0d0c22b0922016c132900b084e1084797900f202a404404a87e3090a0f0c21c81a1201a394c83b82f3202e) (ReplayFast.packedGroup 6 0xbac5a6413b9df23cb209cc3c5025f0a9414d859704dd049e0b282c2806f049c01f80371f0d049e4ed90c28243182430286070df2590a08bc063124a38dc7698117057a3b0c737819d1d8a00fc2b9800b0c2e3b5437b82450f6e1ed4435887708425c9476485451d9e10342ff8e5f0ce1045e4928e3700c6165c002800b1a1a3b2c2d4826a821f1e0c4d092d481ff5b5415782e4816b1a2c07f408b8e8e17bc0db40838bf60ba49ff4035abee17bc487402f8afa0f9a012c025005e4c1c08b9185220a2322012cea9022e46142508ff1004a453c05a848b099e45c40278175211600d48b296a511e100d601282a50536165c002908b022e46142508ff1229e3aa41a9857f04563d9cb808d270069013615280050d9615f4b80402f854a009608b804d11fa459409c811709220134012802f231612647f880830082043a041c13922ca045c248804d004a00bc8c5918509323fc4b5f910503b60b1a017c6cb04561f0480386df0ba1009608b808b09a604e4248804d0106004408480250032047409381611fe200bc05b970d22ca461424c918b1d82115a045c11702721244245808b02120064090811d09ce00be7548ff1005e451402686cb1a3e462c8a7971721160a049199102811704e42488117091601349df86552f26085443388fd0315020e2ca84cf2ab60fc400c93bf0a9a1954bc9897f10cd013609c804d1fe2020c045918b093200b48b2408b822e090c0088d2d03d9020e02681391fe2461c845856f045e323c754917107fe013c1dc802f022e118469e85a722b61ba43d887b90f660884097816b0ec21de43b1875f04e6030c045808307ad01368c381390922045c754908b191e00c48a7804d22ca0114109917107fe065c35a95aa827304e47f8813b214201148c3908b229e05a40cbcd2d231505a62b781171d52132c35a87b70f6621ac3b1954d107645146b29170827704e47f89307022e04ec0f696a4827745948458281108504e6754813902ea453a09cc1390502298a09cc169022f04e409d81171fe212dc8c2413b83b204e68c18ea90272462c31d908b006215e40cb8ff10222125c0d887b10f721edc417878b10d623bc09d96bd09da069c3778521230906c6845813923163aa4265914e832f3aa48458197230e169c0cb91870272462c8c18ea90f72201c9868cc122c9065e754908b006204e48c591830362451408a81972206113c3ba8323229d065e8c1813923164c1c0d8914522ca124c8458ea9229e0a0442184cb2d4a1ec40cb81128363460c09c918b260e4594249823b260e45948458281108606c4b52423ba3164c1c8b2849321163aa4227914f00c60a6c48e8717163104e68a7918321160a0409c8ff104764c1c8b28313228a1bf43d8810728520c8c0ce9102847701341ea916482733aa484580310502453c09581750272508c8c386b90f721de4628802d22e1085e227819d191d07662599184821f0f1c464404d878e23240268c8f078e043c8b08ea9211615ec02081d9269a13c48c241d983b24612026cea9009a013c8819171054a1e0c0308237078e043c1e3917b230a232425b80950082266c3f2820ba66e347c272410f991e043a0f6d16522f612248c241b1a2ca08ec845806108d604e408d918522f623244148432821f043c7f841698942461208bc12b0272422a087d08b22ca1bf43dc9187229e1de4845812b1d520a9409c916102ea25ac491918522e2440c267848907f102d61059103228a043c1388ea902ea0a9484580050b2e02d48b2857b2abe1264327918a816b082c88182a50b2e00148458ea90afe5c04115918b282215e401a8f66807704dc12440398022131400c971704e200ec00280b5214642a401c93cd07b6039422f40398f9a00e205ac59700325c5c138803b016a06848de811723d2481c4218b990f9a47f42109216822f0064b8b827121de1edc43587b1105e03842cb826f0592042412385a5132e224c10d81690362045c421919d024e478431d8d1b1a3a11c41968cf316cd06c6084889304363b1475a81271d9a18ec68d88ff1a3a1d1499341698f861dd46448914822f04244cb90ef0f6a1f5403782ee816b068400c80110b4a420c8ac8e9f131615e43d887b7105e21ac05a8a7722925a8c1fe850f2ab6454205ac57f07ce4c1435684a31a3a454201dc59704561244008970d0342501c093831a805307fc0ce8029041e292c0b480b50076045c0ce8029036105a6199819d00520c6a08bc05d0b2e0014b0e826c80771ab405a819d0052083c0ff831b063e0ccc08f839506fe0e5c7bf83550c6e148c5fd81a10a46045c01d90ac822f42b4aa99210816b0674014805d0b2e02d44e1826c816b0674014820f03fe001405a811704ae0c6c08f81b0822f067408b40b5833a00a42cb80b5033a00a402e825702d20c6a05ac1ff040e02d20e1c59707cd045e01481ff040e165c05ac9c3125900a605a802900820174983859704da0cdca2687df058e41bc25b8703117d00a602e8117016a4c1ca26823700520ac4161809518b212dc2c940b5800a045c02e820f03fe08dc89a80b502db117c76540b5846e07fc107805d022e070c89a82710b2e08aca59930703da085c0b680b5096e42b20b6d0a3279a3d0c07683db092642a4856816d2155085e11b81ff041e017408b81c3226a09c42cb822b2966))))) (q (q (q (ReplayFast.packedGroup 6 0xa145cd4199830e07eca13819884f3054c1ad426b89d200b49e5421b8d6a0ffc72441b98dba1b6c46989b280f701ec363802e83634fa49dd87571c0609e449c41798966148a0b6cb0702da2a8c17293b482db06c4533816d163205e41b98b0715f20ec457795072f0e07b20bcc16d1632299c0bc8a0b163622ac58941b1960e577c590416d94ce2c6c0b68b210372537c42b88950f262c1c0d881ed0e9205e4505949115f20ec41bd8aef0d261fac1a2849f050506e65518dbd160d06c6bc38b0682db05e40b681b108be3c420b6c16d0a2e05e45518511160e282c055839104d606c422f86dd1c7e4d9c033937482db05e46e381b102d905e6583838b2eea2c1a086c745043605e2081c371088a111c21d8407004a323c31782fb26ba0404081964b01460af4a208dc9160a25f45839665282e14e442a879d104206e40dd95e12a4e10b4215810d108615d41db800085f710ec647802506e21114223862f05f60c2c1c583c515e650ac15382bd024a59ecb39979909e627da185c43b191e18bc17242fb86fa51541e242e587162c1a092d66501da0492170c00d002e098418542d783ea53ba16ac4390d110b2e275846b09fa131a15bc00525aa094215ac2bd063d0a46a3780f2850b07d4a0c4283868a1fa20cfc0ab02ed058e1bf830101520ad40b18041033e369c42442759c8633ac79142739b6e3e5a135c67d137909a6006911280af0ffc02b4251800a176a127c74b15ed092e39386e484930a14127424380622dc2094c00d025108f601f844a8477002c46b41e180160782119c609190d084e4c1866884172b1cb7041ed963a072e0e58aa503da2c8c1058afb04262c7c36b83732369084e0e58aa504162bec0c381ed16460dcc3a4800b08ee2832105c20b04262834584837d2ee9084e57181ed1646072c552876b018e2c7ca74939d090d082e9d08b0883db577c58441cb9b7a2c220e3ca6714d216b453041b395322a2a0d8ca67141601bc589419d8cee1a044324197863e004cb6440cd872e59d406686650d520e0a0bdc04f2a6105de2f78906827b18a415b404588be0092009c04100560114009800f001a3334703967b0a463312064d5a12d81024602082c7061e052c048872d03e200340ce97168123010416182a7058e00ac0228013001e00340958ccd1c0e3e7cb3d837f061e0c5406496c1027a0244a1d889e81234ebc68f8090827b080c0bb813d14d6283c134806f1cda3a7416a8eb282ef29444fb806f1c6a3a8c2138eb0827b23ec57940c980820b1c1bf967b1f3e0034009800f1c0e0b0c153802b008a04acb608a6115422c5c57a80c92ca223ea064c041058e4ebca81830f135e347c9fc409182f607046d987d1156a1fd454f402b801a004c0078e07199a0114020812b0056002c16393af061e0c5404882711e5a032468f85d081230b1c1cb837f06e24ebca81800b012204f44be8af3030e5a84b5b83ec827b0a6c152859704de347c09dc0b718690246163839706fe04049d79503296a035410c820b02760a6c152809128820acc09e89ad03b104f615284eb11a6138c3668942827703540808c7d02765c5c09e82e282770b2415d93af160a14d442b883d032e23742718b2928821374153846112a60f2424e4139840604e4857402b808200340078013199a00ac163830f033904e657988fb153d022eaec837f1e7d00ae020800d036207b4bc381392212022c015845f05ad00ae00681b103da5e1c09c80412212022c015813b08be481a09dc013008a06c4020800d03da5e1c09c91090116003c7038a2d005605dc09d82b3120619fc18a85a10b2a2ea42b696b082ef0b4c3bf84a9173100ae0068013001e06c40f69787008204e4884808b199a01140158177046628b20bbd7870d5a0fcc26781772156124c5184177804e117c8ff402b8cba00340648041036207b4bc381392212022c3568013001e381c022802b23c6428c8de933b0f6e21ac0bb83f3099e47840e3866a82ef3b148ed804f0466596a09dc04105850326138813a811704ac0068013001e333470381b103da5e1c0e58203008203244fd8a37011659ec51d40c982560034009800f199a381c0d881ed2f0e072c10180c917222a0c5628b6100de090a064c1b103da5e1c356802b05da032453a834b16b601bc12540c985da04ac0068013001e333470381b103da5e1c09c81cb04060114020802b042608ec2e3823d10f62e2455f806f02aa061c0bb83e10f22030406480e90f3a21945cb81b30cee26a474c423daf0e04e40e5821305da08ec1c39787040608f453e8abb030e59dc12180eb01da000a11ec5c105da1ab4124806f01da0d343f787b7047a5ab47a2822b2ab626ac27042498b4a0bb43568249069a092e3f787b7047a117c73c424982aa05dc3ca88192b89090e0aa81770f221e740c383e101d206d211dc2032e2e32741cc8a9f29a601bc0c38aff01920f82109c2ed054a32741cc83b5153e01bc0aa86250381072ebc3820302f62dcc5ba8a2916ae29e40aa806f02ee1e5440c82a516e629e403781ca82f705ec57941ed801a003c0098ccd09d507669af91c5116106de44f82d283630034009800f199a0114020939d00c6062c163830f033a04ecb8b87831a5e065a0ced33709c5065e44f82d315f9062e00282a482d7141445841698bca4daa0b0cbcb1486) (ReplayFast.packedGroup 6 0xc348ef90c323460c8c102405fa3be000c1d0804f00be50ac15882b3089a184c00180091dda009414d90c306b6090c3d8882f0b2a01d401084c900f649a404891a50212022408d811d2346498431e847509da1f1a044c29b009e017ca1580030012430c2ca80750042184c159807b011249a2048c0030012165403a8021009e017c309942b056601ec934829b218600940158089a05e0cbc44b846b24c1017e0018009009e0b1414d404f809e009403a80090006017c00283750006477c0128075009e017c14d8d1500420cbc00983a1266e334c1878a7e80bf4b5423e404f8012000c9ce838b2f0e013c2e8831f063229fc009811b234a0a6a027c22b001318bc0129001001249940278f8705920094b8d90c2809f009493291df052a002480082c92186013c81782f10d71013e861802524ca477c14a942500121ec43e2804f0026000c03a802100be02fa02bc40326d500261528003004a4b54746900102d9000e012800900064994317900102da0a2c8614003804a01d4001800900ae0f14bc385d080af018c0048003289a005c00683df1226477c03a80890a96015c425408980c60024001944d002e00341ef89132776165c8ef807500420c142b2816900af02f405f400980060024051936b058605a4916400984e2499c8618575004a3bb401882410f6e21ac3d887bd0f8a1eec1178057000a492c00180751b363e1c0448371057a44c42ec86012222477c115926901221bbc37886f50012498c16781dd01d60414bc381f702de198c6e6416f8d5a0ee433787ad0b1a08443cd95e106e90416377838b193503ae25b84a1205e0cbc4e74091804a001403a808b07163cd2044c27124ce430c7768057243a0b0453f8575006209043db87fb000608ac93486f706ee0d3ca4b964d18ea021643380b680af00949328eed2496400449d90c2809f0b2415880950109000e02b8d3b295a492c1dc8eed009e000c9334085a2621f6c92b4003a3be430c152822b24d2009477683630f6a1f543db87fb0f621f1414d825906b6062c13882c900ea0084001808b001248741608a7f0dee0abc177837900de069c7b180e7199a065a004c2bd226217643ed82ab24ae0024042902f065e225caaf932924c212440d3957524c5021603a81e480071f148618eed0062028c0128d9b24362bac422832f044205bc075808506e20af40eb91310bb202243ed800304722b2c567882d2879021693380a31b36487437b837906ee061c150879b0369015e8618eed006200948ef82871a760b2492592670aea090c3d887b30f7a1d8c12680572222499411593b1010a0af416d8319063e041408d8091042a2684186408580ea3bb48ef90c31a7600941439267249615d412187b30ec6015c932803105921ec43de824d2222165c3e2804f01460ee46cd82c122620dc41c583950bb2022410182ab010a05cc1cc970f046635e4931417380063422082c025050e0b2430b81e881331d7439c4075820202cc0b98eed020a089ca3590c3004a0a9414d83630f6220bc03a83a1234a08ac08484c900c249a4aad92610c7611c423a849709da40bc67b926280eb0e0c8618173054a04040128eed23be0d8c3dc87790536041411381fd28d609c4072924b0c1e013c03a832f04565afc045906d01310e0e8618173054a04040128eed23be0d8c3dc8779053602cc082822703fa51ac13880e51cfe492c0278075065e08acb5f808b20da257421b410582e651ac0809619297204149bf80b3123e477c4e082a52c3e21fc1908109004a05cc77690c306c61ee43bc810501a600c4a35827101ca3a4c925804f045601d4934832f0eea266c8d14173804a430c7768289001605b480090c306b6477c01281010176430c776828924c6002c0b696192a06090c3db886b0ba2499c35685ef070606ac48c857d011649a40b98522870736cc33f83972086065a1bdd3f90f120c0c68f436384860d6e2ba9266858b09649de421fa1c241cc87b4219a246187489041d5843e06a20e7cb2d221e2dea01dc03b13ae40b47bb403b8076109cb0191dd00ee332a01dd1491ee63b1401d806300520014185800b20de580c8ee86291e6e086427d85e1010e147c0e781d505890866b01906f1e6e477443380b7039e4c4c163821903aa0a241c9837d140900ee83791e72c064774115803b1e6e47a422f843f2c8a239c25b84a10342478462491d1072e478428f84ed1152428a1a9c23d26750d461e082c6869b11e48e9434b8bde221219fca592b4a278a19bc5751bb103860708fc8865b2a7c17389fa845708ac3658597065a0a6c2e8432d8456165c19643338c1e4e3a197ceed02ea40ba065c4ab019505fe365822b016e15542ac859108ae3b3a028c0511d9905a60b482c281170c2c0bf832f0116095ca4387fd05660d8c2a6833281170cbc0bf83971a2a1a1416382c1016e022c63a432f82fe0cbc19b83970d0a0b1c16080b7019a31d219bc32f02fe165c137805d072e1a141c4954b0e210cbe185817f04ae521c1978b4f06670e5c7e1432f8b4605fe18589190ba205fcb7992ff072e410c18f831902362b9ca26801311190c2e005830b0a010cb6358806286170c2c0468062861759ec2cb822b000a0e6c314800b1a1a5134726945b072e0c7a17dc629001600840c842e58932136a142cdf326ce196a141c22528da)) (q (ReplayFast.packedGroup 6 0xe400a95032c961d3c29d8859110202741a38b4301062eea04eca6f049e2a1200ac015013a547c01c801f2d06035c54385311729035eb2581bc802b0054b41951f2c9600e4138801f00fa2ab45a28a6f06822c9435080d7165a0dfcaec86eb06020f9459d8b3d12260e3c15d904310e5035ea6f885510fa1e7406b409d802a5a0ca8f964b007209c400f807d00160ba44478dc912fa0d04a6f8b2510aa1e7443e809d165a035e1b9877111461b5c0c3854100ca4eac2f680a30bfa12349d2409d8d420dfc18083e51226007200ac09d2d06547cb25801f00721d3c138800b0a76216444080d712fa005400d40d7803e00e43a796832a3e592c29d88591102027406b801514fa2e5459b8b89021617ec0a290d72c5e1a840d681f502e100563a7801514de0aec03994aa82171d3cb25853b10b2220442b8793021606f459b410b802a29bc7078b2481af2954556853115750276b41951f2c96007c01c874f04e2002c29d88570f26035c6e4809d0035035e00f80390e9e5a0ca8f964b0a76216444080d714de005453e40d7803e00e43a796832a3e592c29d88570f26027459b81bd17290276298815709be2cea01cc09d01fa07fc00f800b01ae547cb5b96832c9609c4085801d0a76215c3c9811f035600e47078b60823f17343cf944c8217002c5c8409d81ae007406b82710016173409b81f127764b542c086a11e6e1b3404e40d7aa06002c13885d116ba21c406b8ed08073002c541401faa065a0c633801f00722c145da8a810e8e2e3c2f780731da607045408b8f00e62ed4561964b1e46148c28f86830dd659b4085411580e63b4a030c5a5003900e65408c67003e2ed45828bb30b5e002c2e88b8f00e617bc793401f976a5a0c5618c67023e00e4152961f0536165c030826f022a004400f8cd309d10456633811f0072018408a837f05360a942cb83712d06592c01787470bde042e1d28b7880c30a9400b813b0536018402e82a52d06592c0518951026e02dc0f093670346063201cc2dd13b20a6c12c82a50b2e0b7435f94bf026e00bc275810b199a00e208fc2a52c3e0a6c0508143040e07fc107805d12aa44d43a0811f033a0c6a0a1c2a5026e0a6cb0f85c10b8e04a400b8061028601fc0f04143858e0dfc14d812900c2096415282c3026e32c2094c0a1054a04dc14d961f0b82171cb41807d04de03544329441033a1a6c085801106120c6418d82bd0286047456a88cf0a3a076415f410b80fa19ec4148013008d028614d961f054a171c03e800b0d4209740af8d1f10d20c0c41492c303d20ae408580a082331c74b33401d8252046474682a52a3e01f400581a70ac600743e9827f0c210076005951f054a01f408c8e8d0252069c2b1801c834f19e457e4129854a002c08c8e8d02da547c0f286ad00fa03940d381eb040604a46d985ef03cd04a63c7812884070794a8f9683054a04640d386ad040504a6350869d035604a48a1420380163a340b6888f0e8e592cb50853b10a620944be8dc907b201f40728adb235217ec21d85ef2b8e1dc45798c830432296c12491a083d7002c0b6807d15fa484cb6885ef111d069e08c86bf0fa609fc1f9872b0b32240c8974119854a01f411b81192862044c2d092d512d21e0c26b82b32b7e069c4818582823301f408c8679054a547c068c72d15f9028606880a083d32f8c0448046823307a40f2951f2d060a9406a811903d6442403e800b0e5a0b0c3ef816d054e254c4e687150c3a31c44e68f37119a3894194842709da41b44c484f524f649b4454903483d701f479b89511c4a50ac0d182a7057a1cb41064119846e5a0c0ff93af00ba02e4059882917c6133408c811f22720c5a0f4c237003b01f4a8f801b139a5a0c15282d303d2300401596bf003a255c25e84e32c66265200ed51f03ca002cb5096b72d06592c29d88550f3a37244be801b00fa0074149816d111e1bdc032838d029f0dfc579401d8036300401596bf1736053c15f84b7003907a6005951f054a3724b41897d00fa006c16981e50d5a398c0ba8133025a1a0c5fa8957003a147c25084ed03d23c6c77d83fb1ddd07a668e97472f01079e8cb8eb1220e09248b641e58cfe0e6c1cb8197072e078e821822883af070c35740d78016544c5c8407d811a1cb404686b103ca2374986807d09663254473407d83ca023435888dd13660f1c152930d1e6e035c03381e7005a230c203800b02da01f4072843125d6075c0f489390e863254b2581e30bde2c2a0f1c1e31e464b8c94e83ff162107a66d981c1192a17bc3a3965703c50796033930d25d63cdc06b81e7005a0234152843101ca13ac13584b3113e1cb40ebd20d23de45d45228ece838716b42d881ec836b001c0f541a7831e1f4a0b9c5ef1d0105be18f82c111d200ba0b4c06f0505045683b8829058d041e9868002820b15fc0e140eb840a3e92048c2a503d90206317829f2cca05b203ac2430049017e1448024809f3c5472c8edc80631f2416a40199aaa4812004c0810f963ba2001c04f00061ff415883f300be002413284cf24c2006469283ef0642430c93480251dda00c4144857904821ec4083807523be0224817832f112d0226009899a80eb49a431d91a3022a0bf200cc003009e0fcc26792610ffa0abc158802500be3bb400485951cfe5c641fa9111042a0064134827d24ce) (q (ReplayFast.packedGroup 6 0x5d5420d80850549015600a833309ea4a24012806b0d5a074c0139290809300543fe944128564a3cb1a922a800301244c78a5f007601244c780bb0016174400a80252822000c02a83c9076a592c01f80e50af616e40b682bd06e2028c000817500f603543fe932b0312016481e808b20d901ee4be96a10abe06ea000c00b0092005401d898f004a50440018055079200fc2bd83b702da0af41b880bb014601ecb50897d28ea56140c28183000101ee00a87fd1f75015600a80492822000c37e87b9100e15ec4c7800b0b0e17440b6803f2c3202ec0518a61154200741bd814516210126005816d007e005401d9619004a019c93c8049125e54b41c5837b135d012600a8003001605b401282bd007e02cc2008daf1d4a2c0496987fd0206590c2f792d505fe25c426a870315c900ee059803f002a002c072803b009205b402a80151dd5015691b94110ba2173400182850cb615ec2dc84fb244e0d344334049807641dc05980b9007e005400580e504f60094001857b0dfa16e43d887b5244e20bc3ea8049053616541d082c10cb6469426485e5083a0d34084807b09da120c91e904f2469012677582f48077015405d80b900760a9411596c880770154152803f0076015413d82c1002a000c248884307fa1bf43d8882f016602e4115829b00924a3c96b83a108d6469426492c902125592024c0150092410c21b4049802a000c37e87b50faa1edc3fd80e50091015601d8067058202ec00a977515fa002c0b6800307920ed402a96e1055e223c2f79043259d01560059775002a2bf400183c903c60ed201fc055002a00fc030407d8a460d7c26f8098809f334c089403f807e005410b8015007e002c0128083009a05b2024c2f505de17bc1648da506ed00fe00a8101002a3c5c05c80bb013602cc73c803f1e2a013c012937300fa3c3c04e8e5d061e3aec024802710f2555c35684ed09920ccc20e8113016e3a34040409d8c7600fc088804905e6009a03ec01500f9026e00a849309323c3cb5f8e5c809f3c5478b857b007e3b7402782450f6e21ac4708f0f0136124424c87dd1cb9026e2bd803f048a1edc43588e11e1e10847819471116a19b478885450d5a3a6c19b80b72201020e115966480fb4dcc0fc8f1080c3019c0014059802a039487485b92515015600a81008077005401240398c46244201ac03b05a5007601983ca802b00546808015072e007200fc6b503d90076b41819703c6005601c8015058e02e416080fd003a3cdca6982590d321b5418b401d8072005416380b3058203f407d8f37003a0a6c09b859702de02d406d805916050076152801580aa0074b41801500c2294402a951f003e00d43a7807d026e51b4a2b88552dc221f454e407d954e592c005897d037a2a6a030c01500c20154a8f8b0a80c3005402a951f003e00d479b85ef0ee22bcc030861328ad018602a951f002a007c52f803515b617ec03095c680ab007c01a80152d06072c02a95032c962a7c57e85ef2cde1dc42f985fb15e6515c56d4055aa062c2a01cc38b00725a0cb25837f06e2007c01a801500aa2ae45bf8af316fa537c42c88810bde599c38e82a50b4a443202ac38b2d060154564801f06e2061c01a874f27da04ac543803917765a44051948310ae225400a8b0b00fa2e542d694cf16ca0b7415280b7186a0b0c04f849a80ab5a0c1c5964b06e2007ca86803480735a0c1c5964b06fe005400f803916162bcc0d48a9e80735a0c1c5964b003e0a94050829b0b4a165c09b80391a2a09bc00b80d300aa020c55681a91689020e02a838b06fe0e1cb41964b06e2007c01a874f0bf6020c5438ac916ca061ca3683e302aa214c3f882a1019e0b345ce945108a22ebc2098ca728e9020e01a80552d060e2cb2583712a1a007a02ad6830716592c1bf8371006a007c5bf8a79023217bcae34039854a04dc12c9441227204a201ac01f001600540b695032d06592c5dc8ac5132606a45bd837f058e0b0407e80a30336007c00595032d6e0a9414d816312aa060404d8827263d005600f968300160054a81803517722a0c56294df10ae214c3f387f1007207545bd837f055e0a7499582f70602091c1958b608073540c35f827100162c545ae86a105c2057c68f94a505ee3fb45bd403580725a0ca81964b003e00d42d285b1224a18649ff8b94806b3cdc01c8035003e002ca8196b72d06592c29d88591102188404185ef00a9020e2f78bba80730054a81801f2d0600e430e85b11e6e2e5455d86130ee2515c5b94039aa0600e401a8bbb1e6e015600f800b002a540cb5b96832c9614ec42b88170f262a1c35f82c900fa534ca158b95056201cc707840516ca0f2413080ef0576333405c804680735a0c00a95032c96007c01c85ef26361c742f9941d28ae0f3408a8c3880730a1c1498172806b007c00580152a065adcb4185af007200d41a38a5529be216444085ef0ee2187c53c85f328ad00d600f85af006a00e62d780152a060b2400f9683262e2a1c4cc899d1592520c370890f10ae214c2b88793112a1fc402a871b0d1a1a3c2f487af0ff2222433885f9028a518c1bb80ad014e06b49a18278802b007cb418039002a020ca81874f2c9614ec42b8859112a220404e80d705d22d0c2d7803481af027406b81bd1685035e2d780550e3e0d8204ecbbb049e2d12041d683003e) (ReplayFast.packedGroup 6 0x15a025c0331f9e041c00584332d8900ce317806b006643b400cc019009500ce0358f15025618bc00581dd21da00946868289240a08ac03392d700060fa4019955b251d01ae03582bd03ba002c686862f0326019c0318597289a09b4b87942b2e3235e203ad367115a147a035c62f004e109c025d567000500663178005003208ac6f1802680330f1c02f802700c60adc0358427255a4d7c37f801909ea012c421406b80be0f1c03192d5004e109cac4405f8c5e001402f83df2e1e317c08280932639017e00280030016009c9b193b722120094b3980ed1ad6109c144909a80b35c3c00280630b8645e40d8403f800a018c2a193bb0eae517a01bca551ae62a7a013c0271f5a017c115862e804f38fc02f80591e9615ec01383c7006e00fc4b78fa900d61ee4403801d07fa0c2c956935f1f2212244bd85951f4a5cec0e4889720da3ce2035c0591e9615ec03a403f9c7e197402f8f4b004e01641e380f11eee018c035846b1f2100de32e805f1f56185c02c83c7006e3d2c7c0803f00f6175c2ec80f11f363d742ff8fa680f7091401f87b70a8a056a02fc02700b20f1c02f8025058e4dac00082c3145e0dd2035c3fd02f5017e02f806b0049017e02f8059078e009c012801b07e6137c267887b01e208acae5405f804a017c035c01b1f2201641fe8e3e80bf017c02c83c700361744ae5405f80b23d2c2bd83c7006e09c412087b1105e006c1f984c9099e572c7d28059078e08ac7d680f1058e25b4aab8f39061e3db2019c4990aee0ff48c48c1c804f009c7bb8347068a38fc0ba8f391f5600940158f4b00b20f1c163935f03b60c3cb5f80eb1ed9009e02c83c71c7e00cc7a58f7702ea0a3479c80271f52572c02f8fa7062a076c7d6838101e2004cb5f405f9f5201641e395cb1c7e3d2c7bb828d006634447c8949d0b0a25bc83b805f01e24dac04886c30d921774481405f924e359418c40279eee3d2c1158fad09961edc43580590af60f1c0138f6d0632553424880f11f4e04740ed814d00560092013c22b1f5a3ddc7a584cb0f6e21ac1878f811e9601647d586f7004e19b42108fa509223e6c25884f51f4d016602c8f4b1f5a0a047c3857900d63e9403e93071e72262c02f87b10f6e20bc435836880d73eb403d806a80fb3eb4035cfa900d6015203dc8fd1f0d01ae2d28281020e3ce44c587b1105e3e1c02f85790f6e21ac1b48fa5045e3e9c0718f9b1f560eec2eb8c1508d6133c7ac848b0b1652647b6405f9f0e12cc7d340598d623e1a02ac01b0049013e6d7801a809300ac0f7401b800201249ce80490316006c0f88afc803701240c5801b135e013c92d84eb092228b457e8a7d00da39bca388ec4809f01240c580d08037012400d87572812006c0248609004216f42e188670322092c5ca804f017a28b45c786d11575013e024801b0c12219c01085c30b7a233c0c8804f09be466479b9178809f1d5cb89851920de023c9a340498092016402f805515760e5402740558092016453e801b27622dcc02f8a2d00aa01ac5ca8397009d01ae110819e80bf012402f806b172a19fc0458c4c80d7012403d8abb00b22d6c53e8155145a08840358b732432015436b8373033203a40bb407b8092327400d805f04b2096c010839500f604fc18f876d120501ee1ca81df2d0206741588e07192901ae02493b10035017e024829b19390166024801b064e3272024c0550092016450382eb15ba4e84aef838b276a4264153895280b3015417683eb274228acaef8dbd147a290c4fe8e2d0a6d01565c8804916260fac9d08b83147e577c6de8bc317965244567404f971e2d6c5c991fb14f901269ce805500920164bc3804e80ab0124445805480b34e8402a404f8092017c22e8b81178a36f4aef838b12ce2b345e3837323a90126bc3805914e2088c6de95df2d320e2c02781610e521c9c1d681a903fa0124b04836d00f60bdc03582eb16d258a45e44059a74201644f68a7b044a36f4aef807d14ad016611180812742222c6de95df071658a402c909915a238b45e64081a742222c5ac8dbd2bbe2adc0d48b6c80fb06a4547405f9b7a577cbc3838b2d320eb4394872703fa017c5388161009e01540ea80492c120db417b806b00f60bac5e487eb16d101ee512810d148101ae5a587eb164d017ea698e852982091c02f8a8f179a24dcadd8b6c80bf50ac15394d3048e3a1402f8bc517022b34544951b16cd017ea1582a71d0a01643e88ad1156e58a452b405994f62e14b148b5880ab2f0c51e82eb168d013e4fe8acf05d62aba024cb8314560bac597403f8dee0cda01dc2e52d35000600a8101002a0094000800b0076323ca0b82a502d900ee000801500760af401280b30176002ca088e6521d21f8c1d3803f003643441a6822b10ce174405b8b4f0536022c1d087ed09aa01f201fc01526ba547c05b8d16807700ec1158015004a5dd401f801b2822000485c80bb0582399415784ef011630e201fc0150076504400080b30176002c868859513aa0b0473290e9010e0d343f188e710ce1444274823b06d500eebba80150002323c01d80672b6500ee1528afc800300fc00a805f016602e401f801501ca00ec15e800104f6000c2bd85b90092015414d8237009e345202ac03f002a00ec15e800104f6000c072857b0b72012405980bb251e48ac02c87e300aa)))) (q (q (ReplayFast.packedGroup 6 0x83c25f816d0036480c57f80e90382359c3a794db2a4100c6049805d007e030401884b9136e11540274031818200c401f807a80634ec4077805d0126022406086810c961ccc018941b01b903be049805d0dce056c2d080dd8d62013a060c05d28560acc060827702b5030601f805a8113024c45e405d811200fcbc38093189a069c46e872d01820c6418f82f7025600ac08d810f1342318c44682af00ba2bcc1aa812301ba0dbc15f40ddac162a7a060c03f01261cb4bc38c4d034e0dfc1ca8af3153e592c0d48b04811300fcbc3813b012631340d388dd13661b4c74682df05c603fc15380c1041e037457981ab073e1b5c0448371072a2a7cb2581fb0fa2055457640898632022418f409381de024c18782c101de024c1878313007e0ac4157808904d208547e140938126044415e822b063d04460778c5b007e5e1c0499411063e0e5c0d3942b007e1ff400d8f37117656242f7816c812700fcbc3822b063e0e5c0d38c95221203bc17b813b05860a9c093809316f62b14bc385410221024e01f82ed012603943e88110824f5e1cb258a9f2f0e2bcc3e880b32f0e00fc579819f02d903be077822b063503be115812701de0c6415e839528220404a15802b007e1ab431f814d0ffe1244b5f845500360a04b4d823f21a1049e33f8397063103be98382c3054e59cc884812b2f0e00fc07781f1027103be16182b12ce64424015978701de5c5c3ef8ae701fa5c5c2cb81c5034a219c25b816a807f1d5c4dc8019011e10242e182fb0c5200fc362808d10ce057c031813705860ac41598165273a59cc0e9802b01de03f41a4403f8032023c204862904560bec2e189b90eae1b140468867007e04dc093404ba5da012a0a0d491171504d630b95a515b6016ca5641218746031c11c4059913e0dc4b04820a800b4c1c02c930702420014983806309d605042cb939d09d203f40ae8017127a059c1364121800a4dac9af81350b7a170c03181cd024213c403f4135a6a64d7a070c135047a0382088c173176101166938eb11c9e3a8c759835308421ec40128ea7105e016c2e9800b1d56147c0888ebe8003000402241eb80022a5a0f4c0011fe5079e000968683c3000419f41cf80020cb20dcc001039d008601081b883bf000416541dd8002326a0b1c02102c507660008d088273000409c407f804201fa0aec00102b90546000815083a700845b141cb800213da0e4c0010d2d06f600082348377000415441ad800207da0d3c001215d068e0008a0082470004091419d800232420cdc00115b106660008212832f000479a419380022fba0c8c0011ea9063600091a683130084666418580020d9a0c1c001208905ee00088b882ef0004301417580022ea20b9c00116a905c60008a4e82df00045264161800227720afc02111a9056e010890282af000421941458002516a0a1c0011ffd04f6000889c827700041cc41378042233a094c0010789047e0008a22823b0004b4b41198002343208ac0012d15042e01088a6821300049e2410380025742080c001184103f6000822c81f700044f840f78002284a079c001118903c600089fe81d700044fb40e980022812072c0011451036e0008a0281af00044f440d5800227e2069c001142103460008a20819f000450a40bf8002286a05dc00113e902e600089ec816b000451b40b380022822056c0011431029e00089e48143000450f409d800227ba04dc00113cd026600089f2812b00045074093800227ea048c00113c102160008a1c810700044f54081800228d203ec001147101ee000845a80eb000451d406b8c0e5df2010c001004101868a49085051a3a8a01ed68d168100561638015007a3b747388ee51d42019c76b89df08423b6403b8eda802b00540308edd011e0b1a00acedd00c20b1ca088ed714fe3b9405b8e71002a10847708edb0fc6313c8489367027a3b7c1d484ed11523b9a030c05b1db9008e34f821c8017002c11580228017008c1cd800b072e0d44045806280bf4e7402f818b2082006c0008afd145a2e3c0308a7d024607341cd806d04a62e5459b8749018e538a02fc06b297629f403594bb000228b402f8b8f03162bf400d806d07362e543a494e3000228b40c58afd00da0b5a035d39d00c3000455d8a2d03162bf400d8a7d00da03cc53e8abb171e006497e885929be520c5ca8b9305f60b4202fc22114f9015602a805b802a117a029cae916d60d0a01ed24500a6488c91c8427007a3e0a029d2452486539c6178053247e038c00340578f9a0e3201ec3c7248a001c01e8077071900f600a915f248a490c003809521220ea401e857300b6015c923405bacf242f202bc0cb247e12541e588090f763b8c12190bc80973cdc00c4033a36e124c24c9052803318bc1158019063e0064163862f001600cc0018057140210d404a804a80af002c50092ce8097010400581cd017d00ce983862e803300cc0138019259e1094954803300be100a019c01903260af40128061078e3c4400d83fd25161ff496a8062803318bc00c80332822000a019c01907be00940ee804b006618bc00583c70af6015c14482430f6220bc0359059084208ac824805b00ea343427684f520a603dc31d884308da146c26d406b80160d9202bc3c7003200cc0058e5d08664dd200cc04b003218ba025c0331f9e041c1e3804b00be) (q (ReplayFast.packedGroup 6 0x5602c843f0ea61d6c03180770c0e002c0c582d318e2273433c8057007e50b4a2a80bd0652109c2ff96e102ea41b44c4870f052602ac00a402f80b2062c03a806300ee0114017805304a63894396806b01620b4a029c07500c601dc022802f0016062c01f808f0eae014c33c80c8811f06bc02c402f83161d6c91d80b7005d01de02c843b0c5d011603a804500ea0164005801908760ca4035c059031601ac57e4075872a1cb402c80750c0e32b40bc40758316016400c843b00d62bf4005817b1f29018607480730105016600586508093018c0468018808b002c06e9180806f52b413194b303bd00be6e8903f04cd00767c2800b8016023c3ab8631001600742e1818b0e6618240d880ae803b1024005c0370316410400e818b00ce002c0308ea3273a07a2005c01d0016019c0318597005e00dc05e84eb092201247368eb108423ab47538157008901260c5939d02ee01c40f44037803a019c27584912292455c841842128e24534b518077229d007603380630016165c0c5803f0456007411982bd055e5e4c7e1401d831600fc3048e4d001608ac0338063003a02f401b8335028a0c6a01bc00b00ce0064115818b007e1824726806304c2012415a85a8803b019c031818b007e09843048e4d001608ac00d801d1af21dfa00ec03f0ffa1ddc15e8049063d002e03380630316185c00e803f2476006c39681c9006e002c7f78028806f1e0c0db400b8316007401f86091c9a54d4033806304c20124b7b923b0016028c05e847b006e016439680a90e0d014e33c805e803b13a4a9a96f700ce018c27584910016062c264801d0b361e0c4b4977d00be5b4405e8059057a410c8ae401d831619e402f8053005245248ab9155229615cc156801c80a3315471840159cae0054777848d00e900a676980291d8a039471b80cb084a3b2476780eb01c60142075c02905f23b12072c02900ce3b12065c0291d8a539c76740299da63b3c065802902ae108476440cb878e421a014c3c7210e06840728ecf1cde3b140658ed52cf210847648ecb0f9a0b4c0148f3700b610fc4d28116819739bc762822b08423b2476580cb1d9a12543e682d328e10396031805b1d9502de07280b700321744aef80ef01d6323c0b680f103ae4b4a078c01902da174489d833112e6480c0e1896281df577c077808d00321744929875881df03bc02d806b1e6d03be3588dbd00320a040b6896103ae05e496640eb81d64e7402d8001020e00c400d803f078e17441f98dae81d703ac0a3933681d74cdc0208dbd061e079a072d39d00b5037613a829920dd02962d6874b014a221c44d9658814b1e143cc88a103ea1c2a004d41510aa21f43ce88530fe2217c3a4839f13763fb40c3979f0dae1f4405286fb0c7a054c09082a1018a0022060c67f0ea20c2c11840bf817e19fc34240bf817e19fc3868031000102fe01889c9000102de0188024815b06cc0e3407b851e01ea049c01704d10226018814280f715ac2dd40758ae23da2036c5ad003501760f08a64809f4c7c0f980f4807700ec00140438062174201fc043009e0b9c175816d007e5c0c01881ed018e0b1c051815103d2563a027c043007e00c403681ed01e60174b8183af1b7a013c0c6816d0e521c9c0758193060e06ecb0481d503350176018805d007e04a41158547016e018c9dd944d137e5bc2036c05d00f604f4036830b00e901b603d813d00ba00fc03680bd010608ac00d80731daa3b4c37b801480db0174018806d020a07c2036c07b027a017401f806300da513203dc05d007e00c4b8185d080bb00fc018805d03da05bcb81807c80bb01743778043007e3cb4079922501d205b41d78dbd075a0634394872701d6064c0ff85ab060e214c0dd87f12c120cf40cd818505ee549202ec03f009e017409e89c700e90176b81972902e1013e04a95df01d1010e021803f009e5c0c0674043808607c4021805d00e2006a02ec03f009e01ec9ce800b0396005402e8aad017a3b4c0bf86f71da9017601f807b002a010c018804f27764e7400581cb090e01741b98b2d2bb206642ab8a6e80f7013c01f970300ba00c4243874d009e4b54021803f00360f7403885b30ea654840e58857102e5714af48ae1078e167c25a8f2080db0464163405d809e00fcb818150809f010c0278b51017d013e01881610086013c1768a73037a010c094805d007e013c02182ed14e601b400a8129076236f4599837304a9013e0948dbd008604a4027805dabbe05c2027c0d5014e088c018816100860d1c04285af0e9a04a42d5885710a6067431387f10e361a4406980ad07624cdc07b82f7030e0dcc1ab404395be03c401f803103da2b6c9ce81932906214c3f891fb15ae577c1d883af1b7a0eb40c8819b0e522a6c0ff86d7030e0dcca638356807f0e2c027803f00860e5c0e5403f807e0e2c1ca8a9e809f0e2c01f814e80870e2c0218031007e07b452f8ef502a1010e01f838b01d100fe1c5839506fe0e5c01f8043155a072c0a08b2c8087033c01fc395039e0b9c1cb81cb02a20dfc0ea80e4806300fc0189787025100c6018805d0cee1a040ca8438806301740498733006209fc021840b02b5010e01f809300ba00c439982e304021c9c9b88e8d02da2edc0278d2d00860494074404f807e00c4a6980931d1a1ccc171820904020f64393937105be) (ReplayFast.packedGroup 6 0x36f40168020803f005406895df019d005600a801d0bde028400f80d50ee203dc1bf802b076200d408680d280570054067401f802a36f40674015802a36f45a1802b005e00ac00f8015044a1bbc02095ef000a00e2020c6ef02923254002865d007100ae6de8014803f00546de802f0056215c44a806d003d00ae1129376803f00543a486ef2d3a21644408dbd003e19745a48074803f36f437786b70e3e00148864015844a1d2400a8ab3002e2ab455785ad2a42215c44a801f27c61c7cb37401f8cce2b843a480210cba039c529814b299e01fc5544015804202ac4518015003e00b4020401f8042007c015802d9f3e0e2c53f8145009a039a015c021165a0dfc08682c702c6012200fca6f004229b47cf83b1023204ba00ac22526ee01840108023003e00ac01783b1002a58a401640238e92008ca74881b018a030c05594eb009e08949bb88551042215c42085ef069614b401c842f085a020c38e85f510061264400880907021d84405882f0ef6197c437841100f254cc47f861a80c309c4010405780160c7a025c225044600d2021c00b0341008601f8000801f15fc034800f0536010a007c57f009604144db9305001e4c1c115831b00ce015c2cb80610d5600844ac8866809702342bf810500ae4c1c115831b063e012c030c0670585012e115859706ba0ecc010804b10cd00ae00b801d28ba0062005c0010056002c7cf838b1b7a079a005c011054a001c005405b801a0002029c07100e600d2008c011008700c40004023844a0a42008c05b006e0044021802300c20152021c05b006e010c00d80530109010e02d80370022010c03e8b9300c301c404240438086020423d8b8f014a2a02021c0430246016c29d96b510ae1c7c44a8cfb135e01840bb4085800e3c4a030c03700220e141ec80712d3a215c40b95e9078e021a029c01100e20182008c08916160e6c0448b0b010a014c008817b004d014e6818052810b01dc02986ad00b62bf458280e9044a3cdc04283d903d216d2044c07700a61ab402d80370bde001c9694009830e1d1c004405380a60002042cafd01d21d3c042805314be0cec0638088810b2bf40748085026902260448ada810f001c6d740858d5a021a010c0210bc604dc5194083880232d201ac083006a577c05d4035806a023c04886ef0bde147c0424091813a024c04b80bb010600d404780910306019406b94df10b61d1c05385fb0dd6026cbc380990d260a8c04f86f32b6202e204fc0970176020c0478091006a060c03280d706fa3e7c051809f063e04acabc409f811e024401a865d1c510196a6f885510fa1e7442987f10dae0dcc7f6806527560bdc095865d07160c72049c0930176025e1cb97290105024e04e808f0306024407c81a901ad023e6de80828013002409693ec8013505442a879d044a002409880648113001ca5640878b6600f2042c007259d01fe03f838b14fd01feb4c8729021500f60e18076800b001401e4055800a015203dc005037101de002816c80eb00140ee406b800a02b2034c0052e01018e00281ac80bf00145a7405b800a21c202cc005032d015e002891880a700140444051800a04ea025c00526010126002811e808b001408a4043800a57f2020c005021100de00285d0806b001407d402f800a2d02016c00514e5008e00280b4803f00145a9401d800a021200cc0051665005e0028ab0802b00145954011872e00440208d5680230e6c0f3400b80024c1c115800d00164d7c163829b0116076c836400b801a006c983800b057a068c008829b061e1fb2008c00323e23c42005c00b001b0014021400b853600ac09f81e6800f001402d400180020016002800700163dd40c58f61007e0014016804a800f0064002800b0316001c031800d036a18a41df803f1e6e2f9404b942b058e024c4bd877705620cf41ac8848801b002c00280071162018c00a80190316169414c8f3717ca017c1ff8401003a0f0c089817d0046007a003c019011a0014006800700d23cdc259860708ca004496f400d805a0064002800b001a087c79b84b30c0e114410782bf0023190427580c11c7500360c5801505321ac42b4800b261a4bac0168019011a001430b885d0f661d8c00888d1253a4a9479b94e70d6a01ec976800d03da162c31c911680230064046802d0d62002c98692eb002a0a642b4818b002e001430b842512764a1c81d92830d6a2404a7384b3185e07b494080110a9a1d5c89793be802f0064002800b0316005c2c585891eae09cc0f68f370eae4bb406f401790ba1ecc3b1800b0c2e01ec19c85b704363e6200ac019000a002c71e808d2a6a002c00280191c7a023400a8787001601447404015800a002c71e818b00320234ace86b1120a07b435a8e49188a3caa002c0150092016400b843b03164b5435d8015000a1e0c01684470456181ca1691792e1e00dc0434017802a062c02c86070b2e0944046801700be4eec06c802f0b86006c005939d008a5b0200bc01500b2094404685970c0e002c0c580172776036401785c3006a3e7c022c18b113d005e0c58059002a0944046843f0b2e181c00b942d1c4a027c01785c32239005e00a805904a202342cb86070016062ca268017005e152c61a402f80fe150a00ac015005e4c34358831e802b0164303862d0c5e1d6c3ab802f0016005400d805f0191))) (q (ReplayFast.packedGroup 5 0x4c0c489d2803b007414d85c1001e011c01581d2805f0e541bf81e5000200561648014800b0c9c002402d8ffa0012015c6990009000e0018d70804f000c8684023a8560012010c2590009007e16c8004803b0acc002401785620012006ce6d0007005c0068003003900260298008803b002c18d40178016000c026831a8007005c001800f0e5a002200bc003001e0a92008c22b00ad000e00580110006003418f4011854a08ac02b80038016000a006c0090e5a30fc6d540038622015400b801d003e0004006838b0006000400882bd0045000e00e8011003e022c15e800319de0bdc1bf8395004200cc235803a8043009407082410f6e21ac05181010042095c3fe8f7f2d3618dcad1805e804716a41cb838b072a0dfc051805900c601ec451804480430164031807b1fda1fdc3d080632c965e7a00fc583054a021c96a878312d20c140c7401d8536002200cc03100790046008801784e2016c39640118006015400b801119de0f240008007004e0c940768734802f001c9b14003800e000a00ad64b008a018c03d81a900b1004600396028013005c0088015001201dc0818001007e006c9d0801900de076404a80b300ca036a00cc01b006200f40068084802f36f40084015abbe0042004c00900ee00d4532804b11ca238caef8a6b002a2944a6f806514ba4e841be8159000900560049435001201ac00a8dbd14a10056004807700ba4e8452e8a6500960194aef8a6a801301440004005802a0064002837f0011005600b8018800b006400e80152f0a0b1c0518019003a1bbc00a801f00462b84537800511e6215441095e3166d007e00c801d0dde002400a8021058e097c59280cf01461d2455694df10aa1e7453780fd02aa007c5708683063e2cdc095806f1735007ea4481811381007600c802b002e2d1200cc02b167d005e1cb8040801300ac00480590001002600c801f0012005c00e400980560064016894512922ab41b9800914dd00b6015965700321b5c08e9666803f00ac067802b003e00ba011c39506dd007e11280190dae00ac00f8005283a244432e8c95004607acb394023800e074200fc22500321b5c016966706e20dba00bd491002d006600c801f005a2cc200fc019003e2cc200cc01903ca2cd200cc01916621d3c07b82250d5a250449f80610bde010c9ff834b004600e42fa85f7155619742b58395192a0dbc536812b15c205a433194c480875e1c03d4041817e007e00f802b14de0e5c1cd8aad03c62b840998042803f007c1cd95df005e2d0c5568a6f037e1d2ca0a83972cf6033442a80a3165a1e740c39489263e2b840958d56805b00ac00a8b448057) (q (ReplayFast.packedGroup 2 0x6414b82950051001e00480848007002c152822b0006039c00382a5001e0c7c15a8c9506fe0e5c012801b004e00540164003800e0a940078002800b0154002803100120032002c0552f0e001400882a4800b0a940178395001e03f414d800500263d6c0118f37004d004e14d8021072a0af400f8017003a) (ReplayFast.packedGroup 0 0x480030002006c0028037000d002600180010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36697 : (runProg 6 (evenMask 217) (s36697,get4 s36697 0) p36697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h46 h68 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7100 u40 40),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4771,(R (R (R Z7669 u40 40) u46 46) u92 92),(R u79 Z744 79)⟩,⟨Z1834,(R (R Z5964 u68 68) u82 82),Z1834,Z1834⟩,⟨(R u63 Z2826 63),(R Z6651 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R Z7200 u82 82) u118 118),(R u1 Z200 1)⟩,⟨Z978,(R (R (R Z5008 u32 32) u76 76) u112 112),Z7770,Z978⟩,⟨Z2121,Z6099,Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4116 u76 76),(R (R Z7308 u88 88) u92 92),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1262 90),(R Z5261 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2338,Z6242,Z2338,Z2338⟩,⟨Z3209,(R Z6855 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z618,Z4508,(R Z7545 u88 88),Z618⟩,⟨(R u90 Z1532 90),(R (R Z5668 u100 100) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2575 113),(R (R Z6486 u92 92) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R Z6985 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7120,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4812,(R Z7693 u46 46),(R u15 Z763 15)⟩,⟨(R u38 Z1930 38),(R Z5998 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2882 u40 40),(R Z6702 u118 118),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z244,Z3873,(R (R Z7227 u82 82) u92 92),Z244⟩,⟨(R (R (R Z1020 u68 68) u82 82) u92 92),(R Z5063 u100 100),(R Z7794 u118 118),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨(R u108 Z2163 108),Z6136,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3051 127),(R (R Z6795 u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4184,(R Z7392 u46 46),(R u65 Z447 65)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R Z2399 u102 102),Z6311,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),(R (R Z6878 u46 46) u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4560 u100 100),Z7589,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5735 u32 32),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7013,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7141 u46 46),(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R Z4866 u100 100),(R Z7721 u118 118),(R Z887 u22 22)⟩,⟨Z2009,(R Z6027 u68 68),Z2009,Z2009⟩,⟨(R u49 Z2927 49),(R Z6725 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,(R Z3976 u76 76),(R Z7249 u82 82),Z300⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5142 u32 32),Z7816,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2180,(R Z6164 u118 118),Z2180,Z2180⟩,⟨Z3099,(R Z6817 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z492,Z4323,(R Z7488 u118 118),Z492⟩,⟨Z1402,(R Z5461 u32 32),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6379 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6900,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,Z4668,(R Z7617 u40 40),Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5779 u100 100) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,(R Z6575 u40 40),Z2682,Z2682⟩,⟨Z3501,(R (R Z7039 u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7167 u46 46),(R u65 Z130 65)⟩,⟨Z960,(R (R Z4927 u76 76) u100 100),(R Z7748 u40 40),Z960⟩,⟨Z2083,Z6063,Z2083,Z2083⟩,⟨Z2968,(R (R Z6744 u46 46) u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u76 76),(R (R Z7268 u46 46) u82 82),(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),Z5219,(R Z7842 u118 118),(R Z1179 u88 88)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6203 u82 82),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z6835 u46 46) u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4440,(R Z7522 u88 88),(R u79 Z551 79)⟩,⟨Z1481,(R Z5605 u32 32),Z1481,Z1481⟩,⟨(R u113 Z2538 113),(R Z6435 u46 46),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R (R Z6947 u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z720,(R Z4733 u76 76),(R Z7646 u92 92),Z720⟩,⟨Z1774,(R Z5865 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2743 113),(R Z6615 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,Z7072,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7106,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4780 u112 112),(R (R Z7674 u46 46) u92 92),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),(R (R Z5974 u68 68) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),Z6663,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R (R Z7207 u82 82) u88 88),(R u1 Z211 1)⟩,⟨Z982,(R (R (R Z5017 u76 76) u100 100) u112 112),(R Z7776 u40 40),Z982⟩,⟨Z2131,Z6106,Z2131,Z2131⟩,⟨Z3012,(R (R Z6772 u40 40) u68 68),Z3012,Z3012⟩⟩,⟨⟨Z406,Z4132,Z7322,Z406⟩,⟨(R u90 Z1271 90),(R Z5266 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨Z3222,(R Z6860 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z622 15),(R Z4527 u32 32),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z5710 u32 32) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6495,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,Z6995,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7126 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4838 u32 32),Z7699,(R u79 Z787 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6006 u68 68),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2891,(R Z6710 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z258,Z3878,(R (R (R Z7231 u40 40) u82 82) u92 92),Z258⟩,⟨Z1037,Z5089,(R (R Z7799 u40 40) u46 46),Z1037⟩,⟨Z2167,(R Z6142 u40 40),Z2167,Z2167⟩,⟨(R u127 Z3062 127),(R (R (R Z6799 u40 40) u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4210 u32 32),Z7413,Z455⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6334 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6882 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R Z4580 u100 100),Z7594,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5740 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z6555 u46 46),Z2658,Z2658⟩,⟨Z3463,(R Z7019 u40 40),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7145 u40 40),Z88⟩,⟨Z934,(R Z4894 u112 112),Z7733,Z934⟩,⟨Z2024,(R Z6034 u82 82),Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R Z6730 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R Z7254 u82 82),(R u15 Z309 15)⟩,⟨Z1129,(R Z5147 u32 32),(R (R Z7821 u40 40) u118 118),Z1129⟩,⟨Z2189,(R (R Z6178 u82 82) u88 88),Z2189,Z2189⟩,⟨(R u108 Z3109 108),(R (R Z6821 u68 68) u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4327 u32 32),(R (R Z7502 u88 88) u92 92),(R u90 Z504 90)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5470 u100 100),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u113 Z2525 113),(R Z6398 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6909 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,Z4688,(R Z7627 u46 46),Z707⟩,⟨(R u38 Z1723 38),(R Z5786 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2691,(R Z6586 u46 46),Z2691,Z2691⟩,⟨Z3521,(R Z7043 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z150,Z3773,Z7171,Z150⟩,⟨Z965,(R Z4935 u76 76),(R Z7753 u40 40),Z965⟩,⟨Z2095,Z6071,Z2095,Z2095⟩,⟨Z2986,(R (R Z6748 u68 68) u82 82),Z2986,Z2986⟩⟩,⟨⟨Z356,(R Z4064 u76 76),(R (R (R Z7274 u40 40) u46 46) u82 82),Z356⟩,⟨Z1189,(R Z5237 u100 100),(R Z7852 u118 118),Z1189⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R Z6212 u82 82),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6839 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4456 u112 112),(R (R Z7527 u46 46) u88 88),(R Z562 u76 76)⟩,⟨Z1494,(R Z5614 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z6450 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z6955 u46 46) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4739 u76 76),(R Z7651 u92 92),(R u15 Z726 15)⟩,⟨Z1788,(R Z5899 u88 88),Z1788,Z1788⟩,⟨(R u38 Z2756 38),Z6619,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3578,(R Z7084 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7111 u40 40) u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4800,(R (R Z7684 u46 46) u92 92),(R u79 Z752 79)⟩,⟨Z1897,(R (R Z5982 u68 68) u92 92),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6671,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R (R Z7212 u82 82) u88 88),(R u65 Z225 65)⟩,⟨Z986,(R Z5040 u76 76),(R Z7781 u40 40),Z986⟩,⟨Z2136,(R Z6122 u92 92),Z2136,Z2136⟩,⟨(R u63 Z3024 63),(R Z6783 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4148 u32 32),(R Z7355 u40 40),(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),(R (R Z5273 u100 100) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2380,(R Z6278 u46 46),Z2380,Z2380⟩,⟨(R Z3228 u118 118),(R (R (R Z6865 u40 40) u46 46) u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4540 u32 32) u112 112),(R Z7556 u88 88),(R u15 Z634 15)⟩,⟨(R u86 Z1541 86),(R (R Z5714 u32 32) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2621 113),Z6534,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,(R Z7002 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,Z7131,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4852 u32 32),Z7709,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R (R Z6014 u46 46) u68 68),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6714 u68 68) u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z275,Z3882,(R (R (R Z7236 u82 82) u92 92) u118 118),Z275⟩,⟨(R u86 Z1052 86),Z5099,(R Z7804 u46 46),(R u86 Z1052 86)⟩,⟨Z2172,(R Z6154 u46 46),Z2172,Z2172⟩,⟨Z3075,(R (R (R Z6804 u68 68) u88 88) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z470,(R Z4215 u100 100),(R Z7446 u40 40),Z470⟩,⟨Z1366,(R Z5450 u112 112),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6350 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6890,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4628,(R Z7601 u46 46),Z688⟩,⟨(R Z1656 u88 88),(R (R Z5747 u32 32) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2666,Z6559,Z2666,Z2666⟩,⟨Z3488,Z7024,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7151,(R u1 Z101 1)⟩,⟨Z939,(R Z4904 u76 76),Z7738,Z939⟩,⟨Z2029,Z6042,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6735 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4020,(R (R Z7258 u40 40) u82 82),(R u79 Z328 79)⟩,⟨Z1148,(R Z5155 u100 100),(R (R Z7829 u40 40) u46 46),Z1148⟩,⟨(R u108 Z2218 108),(R Z6190 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3124,(R (R Z6826 u68 68) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),Z4348,(R (R Z7506 u88 88) u92 92),(R u15 Z513 15)⟩,⟨Z1452,(R Z5503 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6410,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z6914 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,Z4704,(R Z7633 u92 92),Z711⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5834 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2698 u100 100),(R Z6594 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3545,(R (R Z7049 u46 46) u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z160,Z3799,(R Z7178 u82 82),Z160⟩,⟨Z970,(R (R Z4956 u76 76) u100 100),Z7758,Z970⟩,⟨Z2107,(R Z6086 u46 46),Z2107,Z2107⟩,⟨(R Z2990 u26 26),(R (R Z6753 u68 68) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4084 u76 76) u100 100),(R (R Z7279 u46 46) u82 82),(R Z375 u40 40)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5245,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R Z2318 u46 46),(R Z6223 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3182,(R (R Z6844 u46 46) u68 68),Z3182,Z3182⟩⟩,⟨⟨Z576,(R Z4470 u32 32),(R (R Z7532 u40 40) u88 88),Z576⟩,⟨Z1500,(R Z5649 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z6458 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z6972 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z4748 u76 76),(R Z7657 u92 92),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),(R Z5954 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u22 22),Z6627,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R (R Z7088 u40 40) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R (R Z7116 u92 92) u118 118),(R u65 Z25 65)⟩,⟨Z758,Z4807,Z7688,Z758⟩,⟨(R Z1919 u102 102),(R Z5991 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R (R Z6695 u46 46) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R Z7219 u82 82),(R u65 Z233 65)⟩,⟨Z990,(R Z5054 u76 76),Z7786,Z990⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6790 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R Z7370 u40 40),(R u65 Z437 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5295,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6294 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),(R (R Z6870 u46 46) u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4549 u32 32),(R Z7565 u88 88),(R u79 Z648 79)⟩,⟨(R u90 Z1545 90),(R Z5726 u32 32),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),Z6539,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3439,Z7008,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,Z7136,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4857 u32 32),(R Z7715 u40 40),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R (R Z6022 u68 68) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z6721 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3914,(R (R Z7241 u40 40) u82 82),(R u86 Z285 86)⟩,⟨(R u86 Z1059 86),(R Z5127 u32 32),(R Z7812 u46 46),(R u86 Z1059 86)⟩,⟨(R u108 Z2176 108),Z6159,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3094 u44 44),(R Z6810 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4244,Z7467,(R Z483 u26 26)⟩,⟨(R Z1388 u92 92),(R Z5457 u32 32),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6363 u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3258 127),(R Z6894 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4648,Z7609,(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5751 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,Z6567,Z2671,Z2671⟩,⟨Z3495,(R Z7033 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R Z7156 u40 40) u118 118),(R u65 Z126 65)⟩,⟨Z949,(R Z4922 u76 76),Z7742,Z949⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6054 u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z6739 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4036 u112 112),(R (R Z7263 u82 82) u118 118),(R u79 Z340 79)⟩,⟨Z1167,Z5210,(R Z7837 u46 46),Z1167⟩,⟨(R u108 Z2225 108),(R Z6198 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3140 63),(R Z6830 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4368,(R (R Z7511 u88 88) u92 92),(R u15 Z524 15)⟩,⟨Z1471,(R Z5588 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6418,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z6925 u40 40),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z715,(R Z4720 u112 112),(R Z7640 u92 92),Z715⟩,⟨Z1765,(R Z5853 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6600,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3551,Z7058,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z165,Z3814,(R (R Z7186 u82 82) u118 118),Z165⟩,⟨Z974,(R (R Z4991 u32 32) u76 76),(R Z7766 u118 118),Z974⟩,⟨Z2112,(R Z6094 u118 118),Z2112,Z2112⟩,⟨(R u90 Z2998 90),(R (R (R Z6757 u40 40) u68 68) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4100 u76 76),(R (R Z7289 u46 46) u82 82),(R Z379 u40 40)⟩,⟨Z1248,Z5255,Z1248,Z1248⟩,⟨Z2328,(R Z6231 u82 82),Z2328,Z2328⟩,⟨(R Z3198 u46 46),(R (R Z6849 u40 40) u68 68),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z7538 u88 88),(R Z588 u44 44)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z5659 u32 32) u112 112),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2550 49),(R Z6472 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z6976 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z4753,(R Z7664 u92 92),(R u15 Z737 15)⟩,⟨Z1817,(R Z5959 u68 68),Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R (R Z6640 u40 40) u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3598,(R Z7094 u88 88),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7101,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4772,(R (R Z7670 u40 40) u92 92),(R u79 Z745 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5966 u68 68),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2834 127),(R Z6658 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z979,(R (R Z5009 u32 32) u76 76),(R Z7772 u46 46),Z979⟩,⟨Z2122,(R Z6102 u82 82),Z2122,Z2122⟩,⟨(R u90 Z3007 90),(R (R Z6763 u68 68) u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4120 u76 76),(R (R Z7313 u40 40) u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1264 90),(R Z5263 u32 32),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2340,(R Z6246 u92 92),Z2340,Z2340⟩,⟨Z3213,(R (R Z6856 u40 40) u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z619 15),Z4512,(R (R Z7546 u40 40) u88 88),(R u15 Z619 15)⟩,⟨(R u90 Z1533 90),(R Z5669 u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6490 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3395,Z6989,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7121 u40 40),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4827 u32 32),Z7694,(R u15 Z765 15)⟩,⟨(R u38 Z1931 38),(R Z5999 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2883 u40 40),(R Z6703 u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z247,Z3874,(R (R Z7228 u82 82) u92 92),Z247⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z5070,Z7795,(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z2164 108),Z6138,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3056 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4188,(R (R Z7393 u46 46) u118 118),(R u65 Z449 65)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨(R (R Z2400 u102 102) u112 112),Z6314,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3245 63),(R (R (R Z6879 u46 46) u68 68) u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4561 u100 100),(R Z7590 u40 40),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5736 u32 32),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6547,Z2645,Z2645⟩,⟨Z3458,Z7015,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7142,(R u65 Z68 65)⟩,⟨(R Z888 u26 26),(R Z4867 u100 100),(R Z7727 u46 46),(R Z888 u26 26)⟩,⟨Z2010,(R Z6028 u68 68),Z2010,Z2010⟩,⟨(R u49 Z2929 49),(R (R Z6727 u46 46) u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R (R Z7250 u40 40) u82 82),(R u15 Z302 15)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z5144 u32 32) u112 112),(R Z7817 u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2181,Z6166,Z2181,Z2181⟩,⟨(R u108 Z3100 108),(R (R Z6818 u68 68) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z495 90),Z4324,(R Z7491 u88 88),(R u90 Z495 90)⟩,⟨Z1403,(R Z5462 u32 32),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R (R Z6386 u46 46) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z6905 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z704,Z4676,(R Z7619 u46 46),Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5783 u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z6578,Z2684,Z2684⟩,⟨Z3505,(R Z7040 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3767,(R (R Z7168 u46 46) u118 118),(R Z139 u68 68)⟩,⟨Z961,(R Z4930 u76 76),(R (R Z7750 u40 40) u46 46),Z961⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨Z2971,(R Z6745 u68 68),Z2971,Z2971⟩⟩,⟨⟨Z349,(R Z4053 u76 76),(R Z7269 u82 82),Z349⟩,⟨(R Z1180 u88 88),Z5220,(R (R Z7849 u46 46) u118 118),(R Z1180 u88 88)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R Z6207 u40 40) u82 82),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6836 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4444,(R Z7523 u88 88),(R u79 Z555 79)⟩,⟨Z1482,(R Z5606 u32 32),Z1482,Z1482⟩,⟨(R u113 Z2539 113),Z6438,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R Z6949 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z721,(R Z4734 u76 76),(R (R Z7648 u46 46) u92 92),Z721⟩,⟨Z1785,(R Z5870 u112 112),Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R Z6616 u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R Z7078 u46 46),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7108 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4781,(R Z7677 u92 92),(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),(R (R Z5976 u68 68) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),(R Z6666 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3847,(R (R (R Z7208 u40 40) u82 82) u88 88),(R u1 Z212 1)⟩,⟨Z983,(R (R Z5018 u76 76) u100 100),(R (R Z7778 u40 40) u46 46),Z983⟩,⟨Z2133,Z6110,Z2133,Z2133⟩,⟨Z3018,(R (R Z6775 u46 46) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4140,Z7331,(R u1 Z408 1)⟩,⟨Z1277,(R Z5267 u32 32),Z1277,Z1277⟩,⟨Z2344,Z6262,Z2344,Z2344⟩,⟨(R Z3224 u118 118),(R (R Z6861 u68 68) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4528 u32 32),(R (R Z7551 u40 40) u88 88),(R u15 Z630 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5711 u32 32) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2598 49),(R Z6507 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z6997 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7128,Z35⟩,⟨(R u79 Z792 79),(R Z4839 u100 100),Z7702,(R u79 Z792 79)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z6007 u68 68),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2902,(R Z6711 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u38 Z262 38),Z3879,(R (R Z7232 u82 82) u92 92),(R u38 Z262 38)⟩,⟨(R Z1046 u22 22),Z5090,(R Z7800 u40 40),(R Z1046 u22 22)⟩,⟨Z2168,(R Z6143 u40 40),Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4212 u32 32),Z7422,Z459⟩,⟨Z1362,Z5440,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6338,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z677,(R Z4584 u100 100),Z7596,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5742 u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2661,(R Z6556 u46 46),Z2661,Z2661⟩,⟨Z3464,(R (R Z7020 u40 40) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R Z7148 u46 46),(R u1 Z89 1)⟩,⟨Z935,(R Z4898 u112 112),(R Z7734 u40 40),Z935⟩,⟨Z2025,(R Z6035 u82 82),Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4004,(R (R Z7255 u82 82) u118 118),(R u15 Z314 15)⟩,⟨Z1130,(R Z5149 u100 100),(R Z7822 u40 40),Z1130⟩,⟨(R Z2212 u44 44),(R Z6182 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),(R (R (R Z6822 u40 40) u68 68) u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4328 u32 32),(R (R Z7503 u88 88) u92 92),(R u90 Z505 90)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5471 u100 100),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u113 Z2526 113),(R Z6399 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R Z6910 u40 40) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4692,(R Z7629 u46 46),Z708⟩,⟨Z1736,(R Z5787 u100 100),Z1736,Z1736⟩,⟨(R Z2694 u100 100),(R Z6587 u46 46),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3524,(R Z7044 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z154,Z3774,(R Z7172 u118 118),Z154⟩,⟨Z966,(R Z4936 u76 76),(R Z7755 u46 46),Z966⟩,⟨Z2096,(R Z6075 u40 40),Z2096,Z2096⟩,⟨(R Z2987 u26 26),(R (R Z6749 u68 68) u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z359,(R Z4072 u76 76),(R (R Z7275 u40 40) u82 82),Z359⟩,⟨Z1192,Z5239,Z1192,Z1192⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z6218 u46 46) u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6840 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4460,(R Z7528 u88 88),Z567⟩,⟨Z1495,(R Z5615 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z6454 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,(R (R Z6957 u88 88) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4740 u32 32) u76 76),(R (R Z7653 u40 40) u92 92),(R u15 Z727 15)⟩,⟨Z1789,(R Z5907 u92 92),Z1789,Z1789⟩,⟨(R u38 Z2761 38),(R Z6622 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3579,(R Z7085 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7112 u92 92),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4801,(R (R Z7685 u92 92) u118 118),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z5984 u68 68) u92 92),Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z6690 u46 46),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z226 65)⟩,⟨Z987,(R Z5041 u76 76),(R Z7783 u46 46),Z987⟩,⟨Z2144,(R Z6124 u92 92),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z6784 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4152 u100 100),(R Z7358 u46 46),(R u1 Z424 1)⟩,⟨(R u90 Z1324 90),(R Z5274 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,Z6282,Z2381,Z2381⟩,⟨(R Z3229 u118 118),(R (R Z6866 u40 40) u68 68),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4542 u32 32),(R (R Z7561 u46 46) u88 88),(R u79 Z645 79)⟩,⟨Z1542,(R (R Z5715 u32 32) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2622 113),Z6535,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7003,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z7133 u46 46),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4853 u32 32),(R Z7710 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R (R Z6015 u46 46) u68 68),Z1989,Z1989⟩,⟨(R Z2910 u88 88),(R Z6716 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u86 Z276 86),Z3884,(R (R Z7237 u82 82) u92 92),(R u86 Z276 86)⟩,⟨(R u86 Z1053 86),Z5100,Z7805,(R u86 Z1053 86)⟩,⟨(R u108 Z2173 108),(R Z6155 u46 46),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3084,(R (R Z6805 u68 68) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z472,Z4224,Z7450,Z472⟩,⟨Z1381,Z5451,Z1381,Z1381⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6354 u88 88) u92 92),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3254 127),Z6891,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z692,(R Z4636 u112 112),Z7604,Z692⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z5748 u32 32) u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2667,(R Z6562 u118 118),Z2667,Z2667⟩,⟨Z3489,(R Z7025 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7152 u40 40),(R u1 Z103 1)⟩,⟨Z940,(R Z4906 u76 76),(R Z7739 u118 118),Z940⟩,⟨Z2066,Z6043,Z2066,Z2066⟩,⟨(R u113 Z2953 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4024,(R Z7259 u82 82),(R u79 Z331 79)⟩,⟨Z1153,(R Z5179 u112 112),(R (R Z7830 u40 40) u118 118),Z1153⟩,⟨(R u108 Z2219 108),(R Z6194 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3126 63),(R (R (R Z6827 u68 68) u92 92) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4356 u112 112),(R (R (R Z7508 u46 46) u88 88) u92 92),(R u15 Z517 15)⟩,⟨Z1464,Z5506,Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z712,Z4708,(R Z7634 u92 92),Z712⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5839 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),(R Z6595 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3546,(R Z7050 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3800,(R (R Z7181 u40 40) u82 82),Z161⟩,⟨Z971,(R Z4963 u76 76),(R Z7763 u46 46),Z971⟩,⟨Z2108,(R Z6087 u46 46),Z2108,Z2108⟩,⟨(R Z2991 u26 26),(R (R Z6754 u68 68) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4092 u76 76),(R (R Z7281 u82 82) u118 118),(R Z376 u40 40)⟩,⟨(R Z1205 u22 22),(R Z5247 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2319 u46 46),(R (R Z6226 u82 82) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3186,(R Z6845 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z577,(R Z4472 u32 32),(R (R Z7535 u46 46) u88 88),Z577⟩,⟨Z1510,(R (R Z5653 u32 32) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6460 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z6973 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R Z4749 u76 76),(R (R Z7658 u92 92) u118 118),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R Z5955 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,Z6628,Z2806,Z2806⟩,⟨Z3591,(R Z7089 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7117 u92 92),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4809 u112 112),Z7689,(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5992 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R (R Z6696 u46 46) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R Z7221 u82 82),(R u65 Z237 65)⟩,⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),Z5058,(R Z7791 u46 46),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6132,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3045 127),(R (R Z6791 u68 68) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,Z7374,(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5307 u112 112),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6298,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6871 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4550 u32 32),(R (R Z7566 u88 88) u118 118),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),(R (R Z5728 u32 32) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2633 113),(R Z6541 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z7009 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7137,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4858 u32 32),(R (R Z7716 u40 40) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2004,(R (R Z6023 u68 68) u118 118),Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R Z6722 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3922,(R (R Z7244 u46 46) u82 82),(R u86 Z287 86)⟩,⟨Z1075,(R (R Z5138 u32 32) u100 100),(R (R Z7813 u46 46) u118 118),Z1075⟩,⟨(R u108 Z2177 108),Z6160,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3095 u44 44),(R (R Z6811 u40 40) u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4248,(R Z7471 u40 40),(R Z484 u26 26)⟩,⟨(R Z1389 u92 92),(R Z5458 u32 32),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6366 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),(R Z6897 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4656,Z7611,(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5752 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2673,Z6568,Z2673,Z2673⟩,⟨Z3496,(R Z7034 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7157 u40 40),(R u65 Z127 65)⟩,⟨Z950,(R Z4924 u76 76),(R Z7744 u46 46),Z950⟩,⟨(R (R Z2080 u102 102) u112 112),Z6058,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2961,(R Z6740 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),Z4040,(R Z7264 u82 82),(R u79 Z341 79)⟩,⟨Z1168,(R Z5211 u32 32),(R (R Z7838 u46 46) u118 118),Z1168⟩,⟨Z2229,(R Z6199 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R Z6831 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4424,(R (R Z7515 u40 40) u88 88),(R u15 Z530 15)⟩,⟨Z1473,(R (R Z5598 u32 32) u100 100),Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R Z6423 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),Z6937,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z716,Z4724,(R Z7643 u92 92),Z716⟩,⟨Z1770,(R Z5857 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R Z6603 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7064 u46 46),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z166,Z3816,(R Z7192 u82 82),Z166⟩,⟨Z975,(R (R Z4992 u76 76) u100 100),Z7767,Z975⟩,⟨Z2113,(R Z6095 u118 118),Z2113,Z2113⟩,⟨(R u90 Z3001 90),(R (R Z6758 u68 68) u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z383,(R Z4104 u76 76),(R (R Z7290 u82 82) u118 118),Z383⟩,⟨(R Z1256 u26 26),Z5256,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,(R Z6232 u82 82),Z2329,Z2329⟩,⟨(R Z3200 u46 46),(R Z6850 u68 68),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z589 u44 44),Z4496,(R (R Z7539 u40 40) u88 88),(R Z589 u44 44)⟩,⟨(R u90 Z1527 90),(R Z5660 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2551 49),(R (R Z6478 u46 46) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R (R Z6978 u46 46) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z4757 u32 32),(R (R Z7665 u92 92) u118 118),(R u15 Z741 15)⟩,⟨Z1821,(R Z5960 u68 68),Z1821,Z1821⟩,⟨(R u63 Z2815 63),(R Z6643 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,Z7097,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7103 u46 46),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R Z4773 u32 32),(R (R (R Z7671 u40 40) u92 92) u118 118),(R u79 Z746 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5967 u68 68),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R Z6659 u46 46),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R (R Z7205 u82 82) u88 88),(R u1 Z206 1)⟩,⟨Z980,(R (R Z5010 u32 32) u76 76),Z7773,Z980⟩,⟨Z2125,(R Z6103 u82 82),Z2125,Z2125⟩,⟨(R u90 Z3009 90),(R (R Z6765 u68 68) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4122,(R Z7317 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1265 90),(R (R Z5264 u32 32) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2341,Z6250,Z2341,Z2341⟩,⟨Z3215,(R Z6857 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4516 u32 32) u100 100),(R (R (R Z7548 u40 40) u46 46) u88 88),(R u15 Z620 15)⟩,⟨(R u86 Z1534 86),(R Z5670 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2594,(R Z6492 u92 92),Z2594,Z2594⟩,⟨Z3399,Z6992,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7124 u46 46),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4828 u100 100),(R Z7695 u118 118),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),(R (R Z6001 u40 40) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2884 u40 40),Z6706,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z249,Z3875,(R (R Z7229 u82 82) u92 92),Z249⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),Z5071,(R Z7796 u118 118),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R u108 Z2165 108),Z6139,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3057 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4206,(R Z7395 u118 118),(R u65 Z450 65)⟩,⟨Z1345,(R Z5432 u32 32),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6318,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6880 u46 46) u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4572 u100 100),Z7591,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5737 u32 32),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6548,Z2647,Z2647⟩,⟨Z3460,(R Z7016 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7143 u118 118),(R u65 Z70 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4888,(R Z7730 u118 118),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,Z6030,Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R Z6728 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3983,(R Z7251 u82 82),(R u15 Z305 15)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5145 u32 32),(R (R Z7819 u40 40) u46 46),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2182,(R Z6170 u82 82),Z2182,Z2182⟩,⟨(R u108 Z3105 108),(R (R Z6819 u68 68) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4325 u32 32),(R (R Z7494 u40 40) u88 88),(R u90 Z502 90)⟩,⟨Z1404,(R Z5463 u32 32),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z6390 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6907 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R Z4680 u112 112),Z7620,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5784 u100 100) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2686,Z6579,Z2686,Z2686⟩,⟨Z3517,(R (R Z7041 u82 82) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3769,(R Z7169 u46 46),Z146⟩,⟨Z963,(R (R Z4933 u76 76) u112 112),(R Z7751 u40 40),Z963⟩,⟨Z2086,Z6067,Z2086,Z2086⟩,⟨Z2976,(R (R Z6746 u68 68) u118 118),Z2976,Z2976⟩⟩,⟨⟨Z353,(R Z4055 u76 76),(R (R Z7270 u82 82) u118 118),Z353⟩,⟨Z1181,Z5221,(R Z7850 u46 46),Z1181⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6210 u82 82),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z6837 u68 68) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R (R Z7524 u40 40) u88 88),(R u79 Z556 79)⟩,⟨Z1490,(R Z5607 u32 32),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6442 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z6951 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z722,(R Z4736 u76 76),(R Z7649 u92 92),Z722⟩,⟨Z1786,Z5872,Z1786,Z1786⟩,⟨(R u113 Z2745 113),Z6617,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z7080 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7109 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4782,(R (R Z7682 u46 46) u92 92),(R u79 Z750 79)⟩,⟨(R u38 Z1879 38),(R Z5978 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),(R Z6667 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,(R (R Z7209 u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z984,(R (R Z5019 u76 76) u100 100),(R Z7779 u40 40),Z984⟩,⟨Z2134,(R Z6114 u88 88),Z2134,Z2134⟩,⟨(R u63 Z3019 63),(R Z6776 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4144,(R Z7333 u92 92),(R u1 Z411 1)⟩,⟨Z1287,(R Z5269 u100 100),Z1287,Z1287⟩,⟨Z2345,Z6270,Z2345,Z2345⟩,⟨(R Z3225 u118 118),(R Z6862 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4532 u32 32),(R (R Z7553 u46 46) u88 88),(R u15 Z632 15)⟩,⟨(R u90 Z1538 90),(R (R Z5712 u32 32) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2608 49),(R Z6518 u46 46),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,Z6998,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7129,(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4849 u32 32) u100 100),(R Z7705 u40 40),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6008 u68 68),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6712 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z265 38),Z3880,(R (R (R Z7234 u46 46) u82 82) u92 92),(R u38 Z265 38)⟩,⟨(R Z1048 u22 22),(R Z5091 u32 32),(R (R Z7801 u40 40) u118 118),(R Z1048 u22 22)⟩,⟨Z2169,Z6146,Z2169,Z2169⟩,⟨Z3071,(R (R (R Z6802 u46 46) u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4213 u100 100),(R (R Z7427 u40 40) u92 92),Z460⟩,⟨Z1363,(R Z5443 u32 32),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6342 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6884 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z679,(R Z4588 u100 100),Z7597,Z679⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5743 u32 32) u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2664,Z6557,Z2664,Z2664⟩,⟨Z3465,(R Z7021 u40 40),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7149,(R u1 Z91 1)⟩,⟨Z936,Z4901,Z7735,Z936⟩,⟨Z2027,(R Z6036 u82 82),Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z6733 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4008 u32 32),(R Z7256 u82 82),(R u15 Z317 15)⟩,⟨Z1132,(R (R Z5153 u100 100) u112 112),(R (R Z7827 u40 40) u46 46),Z1132⟩,⟨(R Z2214 u44 44),(R Z6184 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),(R (R Z6823 u68 68) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4332 u100 100),(R (R Z7504 u88 88) u92 92),(R Z507 u76 76)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5472 u100 100),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2527 113),(R Z6402 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z6911 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z709,(R Z4696 u112 112),Z7631,Z709⟩,⟨Z1758,(R Z5788 u100 100),Z1758,Z1758⟩,⟨(R Z2696 u100 100),Z6590,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3525,(R Z7045 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R (R Z7174 u82 82) u88 88),Z158⟩,⟨Z967,(R Z4954 u76 76),Z7756,Z967⟩,⟨Z2104,Z6078,Z2104,Z2104⟩,⟨(R Z2988 u26 26),(R (R (R Z6750 u68 68) u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z365,(R Z4076 u76 76),(R (R (R Z7276 u40 40) u82 82) u118 118),Z365⟩,⟨Z1201,(R Z5243 u112 112),Z1201,Z1201⟩,⟨Z2295,(R (R Z6219 u46 46) u82 82),Z2295,Z2295⟩,⟨Z3175,(R (R Z6841 u40 40) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z568,Z4464,(R (R Z7529 u88 88) u118 118),Z568⟩,⟨Z1496,(R Z5616 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z6455 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R Z6964 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4741 u76 76) u100 100),(R Z7654 u92 92),(R u15 Z728 15)⟩,⟨Z1791,Z5915,Z1791,Z1791⟩,⟨Z2764,(R Z6623 u118 118),Z2764,Z2764⟩,⟨Z3582,(R Z7086 u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7114 u46 46) u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4802 u32 32),(R Z7686 u92 92),(R u79 Z755 79)⟩,⟨Z1913,(R Z5986 u68 68),Z1913,Z1913⟩,⟨Z2855,(R Z6691 u46 46),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R (R Z7214 u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z988,(R (R Z5047 u76 76) u112 112),Z7784,Z988⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨(R u63 Z3031 63),(R (R Z6786 u40 40) u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4160,Z7367,(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),(R Z5275 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2384,(R Z6286 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R (R (R Z6867 u40 40) u68 68) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4544 u32 32),(R (R (R Z7562 u46 46) u88 88) u118 118),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5716 u32 32) u100 100),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2623 113),Z6536,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3436,(R Z7005 u46 46),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,Z7134,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4855 u32 32) u112 112),(R Z7712 u40 40),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1999 u40 40),(R Z6018 u68 68),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6717 u68 68) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3885,(R Z7238 u82 82),(R u86 Z281 86)⟩,⟨(R u86 Z1057 86),(R Z5116 u32 32),(R Z7806 u118 118),(R u86 Z1057 86)⟩,⟨(R u108 Z2174 108),(R Z6156 u46 46),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,(R (R Z6806 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),(R Z4238 u112 112),(R Z7454 u40 40),(R Z480 u26 26)⟩,⟨Z1382,Z5453,Z1382,Z1382⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6358 u88 88),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3256 127),Z6892,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4640,Z7606,(R Z693 u46 46)⟩,⟨Z1659,(R (R Z5749 u32 32) u112 112),Z1659,Z1659⟩,⟨Z2669,(R Z6563 u118 118),Z2669,Z2669⟩,⟨Z3491,(R Z7031 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7154 u40 40) u46 46),(R u1 Z104 1)⟩,⟨Z941,(R (R Z4910 u32 32) u76 76),Z7740,Z941⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6050,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6737 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R (R Z7261 u46 46) u82 82),(R u79 Z334 79)⟩,⟨Z1154,Z5190,(R Z7831 u40 40),Z1154⟩,⟨(R u108 Z2223 108),(R Z6195 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4360,(R (R Z7509 u88 88) u92 92),(R u15 Z518 15)⟩,⟨Z1465,Z5507,Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z6916 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z713,(R Z4712 u112 112),(R (R Z7636 u40 40) u92 92),Z713⟩,⟨(R Z1762 u100 100),(R Z5843 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z6598,Z2700,Z2700⟩,⟨Z3547,(R (R Z7051 u82 82) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3810,(R (R Z7184 u46 46) u82 82),Z162⟩,⟨Z972,(R (R Z4980 u32 32) u76 76),(R (R Z7764 u46 46) u118 118),Z972⟩,⟨Z2109,Z6090,Z2109,Z2109⟩,⟨Z2994,(R (R Z6755 u68 68) u82 82),Z2994,Z2994⟩⟩,⟨⟨(R Z377 u40 40),(R Z4096 u76 76),(R (R Z7287 u46 46) u82 82),(R Z377 u40 40)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5248 u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2326,(R (R Z6227 u82 82) u118 118),Z2326,Z2326⟩,⟨Z3188,(R (R Z6846 u68 68) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z579,Z4484,(R Z7536 u88 88),Z579⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5656 u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2548 49),(R (R Z6467 u40 40) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R Z6974 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),(R Z4750 u76 76),(R Z7659 u92 92),(R u15 Z735 15)⟩,⟨(R Z1814 u100 100),(R Z5957 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2808 63),(R Z6631 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3593,(R (R Z7091 u46 46) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,Z7118,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4810,(R Z7690 u40 40),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5994 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R Z6698 u46 46),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R (R Z7223 u46 46) u82 82),(R u65 Z238 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5061,(R (R Z7792 u46 46) u118 118),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6134,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3049 127),(R (R Z6793 u68 68) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4176 u112 112),(R Z7380 u40 40),(R u65 Z441 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5308 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2397 u112 112),(R Z6302 u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z6872 u68 68) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4551 u32 32),(R Z7568 u92 92),(R u79 Z657 79)⟩,⟨Z1553,(R Z5731 u32 32),Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R Z6542 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7010,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7138 u40 40),(R u1 Z44 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4864 u100 100) u112 112),(R Z7717 u40 40),(R (R Z885 u22 22) u26 26)⟩,⟨Z2006,(R Z6025 u68 68),Z2006,Z2006⟩,⟨(R u49 Z2921 49),(R Z6723 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3950,(R Z7245 u82 82),(R u86 Z290 86)⟩,⟨(R u86 Z1110 86),(R Z5140 u32 32),(R Z7814 u46 46),(R u86 Z1110 86)⟩,⟨(R u108 Z2178 108),(R Z6162 u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),(R Z6812 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4320,(R Z7475 u46 46),(R Z485 u26 26)⟩,⟨(R Z1390 u92 92),(R Z5459 u32 32),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2509 49),(R (R Z6373 u40 40) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6898,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4660 u112 112),(R Z7612 u40 40),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5770 u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z6570,Z2678,Z2678⟩,⟨Z3498,Z7035,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7159 u46 46),(R u65 Z128 65)⟩,⟨Z951,(R Z4925 u76 76),Z7745,Z951⟩,⟨(R (R Z2081 u100 100) u112 112),Z6059,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2965,(R (R Z6741 u40 40) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),Z4044,(R (R Z7265 u40 40) u82 82),(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R Z5212 u100 100),(R Z7839 u46 46),(R Z1176 u88 88)⟩,⟨Z2241,(R Z6200 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z6832 u40 40) u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4428 u32 32),(R (R Z7518 u46 46) u88 88),(R u15 Z531 15)⟩,⟨Z1478,(R Z5601 u32 32),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6426,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u112 112),(R Z6939 u40 40),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z717,Z4728,(R Z7644 u92 92),Z717⟩,⟨Z1771,(R Z5859 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2738 113),Z6606,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R Z7066 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z167,Z3823,(R Z7193 u82 82),Z167⟩,⟨Z976,(R (R (R Z5002 u32 32) u76 76) u100 100),(R Z7768 u118 118),Z976⟩,⟨Z2115,Z6097,Z2115,Z2115⟩,⟨Z3003,(R (R (R Z6760 u46 46) u68 68) u82 82),Z3003,Z3003⟩⟩,⟨⟨Z394,(R (R Z4108 u76 76) u112 112),(R Z7291 u82 82),Z394⟩,⟨(R Z1259 u26 26),(R (R Z5258 u32 32) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,⟨(R Z3201 u46 46),(R (R Z6852 u46 46) u68 68),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4500 u112 112),(R Z7543 u88 88),(R Z590 u44 44)⟩,⟨(R u86 Z1528 86),(R Z5661 u32 32),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2569 113),(R Z6482 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R (R Z6980 u92 92) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4758 u100 100),(R Z7666 u92 92),(R u79 Z742 79)⟩,⟨Z1822,(R (R Z5962 u68 68) u82 82),Z1822,Z1822⟩,⟨(R u63 Z2821 63),(R Z6644 u40 40),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7104,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R Z4774 u100 100),(R (R Z7672 u40 40) u92 92),(R u79 Z747 79)⟩,⟨Z1871,(R Z5970 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6662,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R (R Z7206 u82 82) u88 88),(R u1 Z207 1)⟩,⟨Z981,(R (R Z5011 u32 32) u76 76),Z7775,Z981⟩,⟨Z2130,(R Z6104 u82 82),Z2130,Z2130⟩,⟨(R u90 Z3010 90),(R (R Z6767 u68 68) u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4124,(R (R Z7318 u88 88) u118 118),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),(R Z5265 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z6254,Z2342,Z2342⟩,⟨Z3219,(R (R Z6859 u46 46) u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z621 15),(R Z4524 u32 32),(R (R Z7549 u40 40) u88 88),(R u15 Z621 15)⟩,⟨(R u86 Z1535 86),(R Z5698 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2595 49),Z6494,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z6994 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,Z7125,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4835,(R Z7698 u40 40),(R u79 Z786 79)⟩,⟨(R u38 Z1943 38),(R (R Z6003 u40 40) u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2885 u40 40),Z6707,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u38 Z256 38),Z3876,(R (R Z7230 u82 82) u92 92),(R u38 Z256 38)⟩,⟨Z1023,Z5072,(R Z7797 u40 40),Z1023⟩,⟨(R u108 Z2166 108),Z6140,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3061 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4208,(R Z7397 u118 118),(R u65 Z452 65)⟩,⟨Z1355,(R Z5433 u100 100),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6326,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6881 u68 68) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R (R Z4576 u100 100) u112 112),(R Z7593 u46 46),Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5739 u32 32) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z6554 u46 46),Z2652,Z2652⟩,⟨Z3462,(R (R Z7018 u40 40) u46 46),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3733,Z7144,(R (R Z87 u68 68) u82 82)⟩,⟨Z917,(R Z4890 u112 112),Z7731,Z917⟩,⟨Z2016,Z6031,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,(R (R Z7253 u46 46) u82 82),(R u15 Z308 15)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5146 u32 32),(R Z7820 u40 40),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2187,(R Z6174 u82 82),Z2187,Z2187⟩,⟨Z3108,(R (R Z6820 u68 68) u92 92),Z3108,Z3108⟩⟩,⟨⟨Z503,(R Z4326 u32 32),(R Z7500 u88 88),Z503⟩,⟨Z1414,(R (R Z5469 u100 100) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R Z6391 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z6908 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,Z4684,Z7622,Z706⟩,⟨Z1712,(R (R Z5785 u100 100) u112 112),Z1712,Z1712⟩,⟨Z2688,Z6580,Z2688,Z2688⟩,⟨Z3519,(R Z7042 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z148,Z3771,(R Z7170 u118 118),Z148⟩,⟨Z964,(R Z4934 u76 76),(R (R Z7752 u40 40) u118 118),Z964⟩,⟨Z2089,Z6070,Z2089,Z2089⟩,⟨Z2977,(R Z6747 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z354,(R Z4056 u76 76),(R Z7271 u82 82),Z354⟩,⟨Z1188,(R Z5236 u32 32),(R (R Z7851 u46 46) u118 118),Z1188⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6211 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6838 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R Z7525 u88 88),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5613 u100 100) u112 112),Z1491,Z1491⟩,⟨Z2541,Z6446,Z2541,Z2541⟩,⟨Z3324,(R (R Z6952 u40 40) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z723,(R Z4738 u76 76),(R (R Z7650 u92 92) u118 118),Z723⟩,⟨Z1787,Z5891,Z1787,Z1787⟩,⟨(R Z2750 u118 118),Z6618,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,(R (R Z7083 u88 88) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7110 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4783,(R (R (R Z7683 u46 46) u92 92) u118 118),(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),(R Z5979 u68 68),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2849 127),Z6670,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R (R (R Z7211 u46 46) u82 82) u88 88),(R u65 Z221 65)⟩,⟨Z985,(R (R Z5020 u76 76) u100 100),(R (R Z7780 u40 40) u118 118),Z985⟩,⟨Z2135,Z6118,Z2135,Z2135⟩,⟨(R u63 Z3023 63),(R (R Z6777 u68 68) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4146 u32 32),(R (R Z7336 u40 40) u92 92),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R Z5270 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6271,Z2347,Z2347⟩,⟨(R Z3227 u118 118),(R (R Z6863 u40 40) u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4536 u32 32),(R (R Z7555 u88 88) u118 118),(R u15 Z633 15)⟩,⟨(R u90 Z1539 90),(R (R (R Z5713 u32 32) u100 100) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),Z6522,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,Z7000,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R Z7130 u40 40),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4851 u32 32),(R Z7708 u46 46),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R Z6013 u46 46) u68 68),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6713 u68 68),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3881,(R (R Z7235 u82 82) u92 92),(R Z268 u22 22)⟩,⟨(R u86 Z1051 86),(R Z5092 u100 100),(R Z7802 u40 40),(R u86 Z1051 86)⟩,⟨Z2171,Z6147,Z2171,Z2171⟩,⟨Z3073,(R (R Z6803 u68 68) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z463,(R Z4214 u100 100),Z7444,Z463⟩,⟨Z1364,(R Z5444 u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6889 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,Z4624,Z7599,Z682⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5746 u32 32),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2665,Z6558,Z2665,Z2665⟩,⟨Z3467,(R Z7023 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R Z7150 u118 118),(R u1 Z92 1)⟩,⟨Z938,Z4902,(R Z7737 u46 46),Z938⟩,⟨Z2028,Z6038,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u100 100),(R Z7257 u82 82),(R u15 Z320 15)⟩,⟨Z1133,(R Z5154 u100 100),(R (R (R Z7828 u40 40) u46 46) u118 118),Z1133⟩,⟨(R u108 Z2217 108),(R (R Z6186 u82 82) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3119 u92 92),(R (R (R Z6825 u46 46) u68 68) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z512,Z4344,(R (R (R Z7505 u40 40) u88 88) u92 92),Z512⟩,⟨Z1447,(R Z5484 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6406,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z6913 u46 46) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z710,Z4700,(R Z7632 u118 118),Z710⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5824 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2697 u100 100),Z6591,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3536,(R (R Z7046 u40 40) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R (R Z7176 u82 82) u92 92),Z159⟩,⟨Z969,(R (R Z4955 u32 32) u76 76),(R Z7757 u118 118),Z969⟩,⟨Z2105,Z6079,Z2105,Z2105⟩,⟨(R Z2989 u26 26),(R (R (R Z6752 u68 68) u82 82) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z370,(R (R Z4080 u32 32) u76 76),(R (R Z7277 u40 40) u82 82),Z370⟩,⟨(R (R Z1203 u22 22) u32 32),Z5244,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2315,(R Z6222 u82 82),Z2315,Z2315⟩,⟨Z3177,(R Z6842 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z573,Z4468,(R Z7530 u88 88),Z573⟩,⟨Z1497,(R Z5643 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R Z6456 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3345,Z6970,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4747 u76 76) u112 112),(R (R Z7656 u46 46) u92 92),(R u15 Z730 15)⟩,⟨Z1809,Z5951,Z1809,Z1809⟩,⟨(R u38 Z2767 38),Z6626,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3585,(R Z7087 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7115 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4803 u100 100),(R (R Z7687 u92 92) u118 118),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R Z5990 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z6694 u46 46) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7217 u82 82),(R u65 Z232 65)⟩,⟨Z989,(R (R Z5053 u76 76) u112 112),(R Z7785 u118 118),Z989⟩,⟨Z2146,Z6130,Z2146,Z2146⟩,⟨(R u63 Z3035 63),(R (R Z6789 u46 46) u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R Z7368 u118 118),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5276 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2393,Z6290,Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R (R Z6868 u40 40) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4548 u32 32),(R (R Z7564 u88 88) u118 118),(R u79 Z647 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5725 u32 32),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2624 113),Z6538,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,Z7006,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R Z7135 u118 118),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4856 u32 32),(R (R Z7714 u40 40) u46 46),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6019 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R (R Z6719 u68 68) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z284,Z3902,(R Z7239 u82 82),Z284⟩,⟨(R u86 Z1058 86),(R Z5117 u100 100),Z7807,(R u86 Z1058 86)⟩,⟨(R u108 Z2175 108),Z6158,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3092 u44 44),(R Z6808 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4240 u112 112),Z7458,(R Z482 u26 26)⟩,⟨Z1387,(R (R Z5454 u32 32) u100 100),Z1387,Z1387⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6362 u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4644,(R Z7608 u46 46),(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5750 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,Z6566,Z2670,Z2670⟩,⟨Z3493,(R (R Z7032 u46 46) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z113,Z3760,(R Z7155 u40 40),Z113⟩,⟨Z948,(R (R Z4911 u76 76) u100 100),(R Z7741 u40 40),Z948⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6051,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R Z6738 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4032,(R Z7262 u82 82),(R u79 Z335 79)⟩,⟨Z1155,Z5209,(R (R Z7832 u40 40) u118 118),Z1155⟩,⟨(R u108 Z2224 108),(R Z6196 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R Z6829 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4364,(R (R (R Z7510 u88 88) u92 92) u118 118),(R u15 Z519 15)⟩,⟨Z1470,(R Z5587 u32 32),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6414,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6923,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z714,(R Z4716 u112 112),(R (R Z7639 u46 46) u92 92),Z714⟩,⟨(R Z1763 u102 102),(R Z5849 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),Z6599,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3548,(R Z7052 u82 82),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z164,Z3813,(R Z7185 u82 82),Z164⟩,⟨Z973,(R (R Z4981 u76 76) u100 100),(R Z7765 u46 46),Z973⟩,⟨Z2110,Z6091,Z2110,Z2110⟩,⟨(R u90 Z2995 90),(R (R Z6756 u68 68) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4098 u76 76),(R (R (R Z7288 u46 46) u82 82) u118 118),(R Z378 u40 40)⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨Z2327,(R Z6230 u82 82),Z2327,Z2327⟩,⟨Z3195,(R Z6847 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z587 u44 44),Z4488,(R (R Z7537 u88 88) u118 118),(R Z587 u44 44)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5658 u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2549 49),(R Z6470 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R (R Z6975 u40 40) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z736 15),Z4751,(R (R Z7663 u46 46) u92 92),(R u15 Z736 15)⟩,⟨(R Z1815 u100 100),(R Z5958 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2811 63),(R (R Z6639 u40 40) u46 46),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R (R Z7093 u88 88) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,Z7119,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4811,Z7691,(R u15 Z762 15)⟩,⟨Z1923,(R Z5995 u68 68),Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R Z6699 u46 46),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7226 u82 82),(R u65 Z239 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5062 u32 32),(R Z7793 u46 46),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6135,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3050 127),(R (R (R Z6794 u68 68) u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4180,(R Z7384 u46 46),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5310,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6310,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),(R Z6873 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4552 u32 32),Z7588,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5734 u32 32) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6543 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z7012 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7139,(R u1 Z45 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4865 u100 100),Z7720,(R (R Z886 u22 22) u26 26)⟩,⟨Z2007,(R Z6026 u68 68),Z2007,Z2007⟩,⟨(R u49 Z2926 49),(R (R Z6724 u40 40) u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3966,(R Z7248 u82 82),(R Z295 u102 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5141 u32 32),(R Z7815 u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2179,(R Z6163 u118 118),Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R (R Z6814 u46 46) u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4321,(R (R Z7484 u46 46) u118 118),(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),(R (R Z5460 u32 32) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2511 49),(R Z6378 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6899 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4664,(R (R Z7614 u40 40) u46 46),Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5775 u100 100) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2680,Z6571,Z2680,Z2680⟩,⟨Z3500,(R Z7036 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7161 u118 118),(R u65 Z129 65)⟩,⟨Z952,(R (R Z4926 u32 32) u76 76),Z7747,Z952⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6062,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2966,(R Z6742 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z4048,(R Z7266 u82 82),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R Z5218 u112 112),(R Z7840 u118 118),(R Z1177 u88 88)⟩,⟨(R u108 Z2271 108),(R Z6202 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3153 127),(R Z6833 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4432 u100 100),(R Z7519 u88 88),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5604 u32 32) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2537 113),(R Z6434 u46 46),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z6943,Z3317,Z3317⟩⟩,⟨⟨Z718,Z4732,(R (R Z7645 u40 40) u92 92),Z718⟩,⟨Z1772,(R Z5864 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2739 113),Z6607,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,Z7067,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R (R Z7198 u46 46) u82 82),Z194⟩,⟨Z977,(R (R Z5005 u32 32) u76 76),(R Z7769 u40 40),Z977⟩,⟨Z2116,Z6098,Z2116,Z2116⟩,⟨(R u90 Z3004 90),(R (R Z6761 u68 68) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4112 u76 76),(R (R Z7292 u82 82) u118 118),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1260 u26 26),(R Z5260 u32 32),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2331,(R Z6238 u88 88),Z2331,Z2331⟩,⟨(R Z3203 u46 46),(R (R Z6854 u68 68) u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z591 u44 44),Z4504,(R (R Z7544 u88 88) u118 118),(R Z591 u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5662 u32 32),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2570 113),(R Z6483 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z6981 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4769,(R (R Z7667 u40 40) u92 92),(R u79 Z743 79)⟩,⟨Z1828,(R (R Z5963 u68 68) u82 82),Z1828,Z1828⟩,⟨(R u63 Z2824 63),(R (R Z6647 u40 40) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3620,Z7099,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36697 ok36697)
