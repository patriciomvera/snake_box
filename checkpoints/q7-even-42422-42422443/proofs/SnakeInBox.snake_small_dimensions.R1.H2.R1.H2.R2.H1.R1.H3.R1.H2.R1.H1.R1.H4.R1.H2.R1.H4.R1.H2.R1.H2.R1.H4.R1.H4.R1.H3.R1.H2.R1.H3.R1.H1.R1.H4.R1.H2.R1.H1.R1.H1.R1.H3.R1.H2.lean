import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s21667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497658934) (lf 57349) (lf 57349)) (node (lf 16376045746) (lf 131954281152576) (lf 16376045746) (lf 16376045746)) (node (lf 68725987057741) (lf 1044946171204460618) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 972878681830260792) (lf 2023647) (lf 2023647))) (node (node (lf 1187973) (lf 131954482479188) (lf 1187973) (lf 1187973)) (node (lf 1581121) (lf 136347495694420) (lf 1581121) (lf 1581121)) (node (lf 134155989721284) (lf 9002758780282980319240) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424567) (lf 1098999263142969436) (lf 3424567) (lf 3424567))) (node (node (lf 3959660571) (lf 1116978477548240924) (lf 3959660571) (lf 3959660571)) (node (lf 7315497029) (lf 122610311200788) (lf 7315497029) (lf 7315497029)) (node (lf 1990771) (lf 115454224334868) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 127005338427527) (lf 14630469672) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327672045637) (lf 105015306715186) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 8560262118987189125158) (lf 141303956283609) (lf 141303956283609)) (lf 89620666974236))) (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 131955220676686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 122609640243282) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018097) (lf 108858899480636) (lf 17249018097) (lf 17249018097))) (node (node (lf 13892968591) (lf 1117024662070427760) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 105012487602184) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 1044909887320457224) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 10478020867438799962132) (lf 10469670940) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1071978770998050958) (lf 882796792805621798) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 972892974139195412) (lf 66528306159701) (lf 66528306159701)) (lf 3195253)) (node (node (lf 32438747488267) (lf 837769598329110582) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211661586583) (lf 118760074313788) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 972885277557686314) (lf 8389615675) (lf 8389615675)) (lf 89620667432988))) (node (node (node (lf 1105927) (lf 13826023502) (lf 1105927) (lf 1105927)) (node (lf 12953526453) (lf 16107044960) (lf 12953526453) (lf 12953526453)) (node (lf 942183) (lf 120953527591004) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 134148204101692) (lf 3490065) (lf 3490065))) (node (node (lf 12013756563) (lf 102264245534736) (lf 12013756563) (lf 12013756563)) (node (lf 127008023109831) (lf 990896930509520904) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 8560262102494514708488) (lf 7315742795) (lf 7315742795)) (lf 3260753)) (node (node (lf 1564833) (lf 9298140883638609985564) (lf 1564833) (lf 1564833)) (node (lf 1728595) (lf 1098969576328912934) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 909818389160345638) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3506557)) (node (node (lf 1581231) (lf 16107602032) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 1004421477313478724) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 9003056040948131495986) (lf 68727329366077) (lf 68727329366077)) (lf 10939531304))) (node (node (node (lf 22541129293829) (lf 112161125564492) (lf 22541129293829) (lf 22541129293829)) (node (lf 68723839311931) (lf 1135019264605683788) (lf 68723839311931) (lf 68723839311931)) (node (lf 1597603) (lf 882780298318872584) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 9003056050843736145988) (lf 3326245) (lf 3326245))) (node (node (lf 12282159239) (lf 138548129792016) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 122607492284436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 101158828195860) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 6510092321) (lf 981886979388424232) (lf 6510092321) (lf 6510092321)) (node (lf 51133264076883) (lf 12818677802) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943)) (lf 837759150552727568)) (node (node (lf 1378164161762451474) (lf 12214599734) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675162) (lf 990900776048754758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 882806689282687032) (lf 1007735) (lf 1007735)) (lf 112162266964044)))) (node (node (node (node (lf 90119) (lf 864793393975787578) (lf 90119) (lf 90119)) (node (lf 31339772796951) (lf 1135012667535917120) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995575837) (lf 122609103372362) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 9003002001051137835064) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286277) (lf 1080981571400237142) (lf 1286277) (lf 1286277)) (node (lf 11806492703664705601568) (lf 1117010363385905238) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 9002812823478508863496) (lf 6912794663) (lf 6912794663)) (lf 3391803)) (node (node (lf 10537361547) (lf 12080873500) (lf 10537361547) (lf 10537361547)) (node (lf 13758980293) (lf 12818677780) (lf 13758980293) (lf 13758980293)) (node (lf 8255332403) (lf 7248248852) (lf 8255332403) (lf 8255332403)) (lf 3228009)) (node (node (lf 1035923583015338118) (lf 16912449576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 882810542673657912) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 1044926380263669798) (lf 136905641107641) (lf 136905641107641)) (lf 837759151358033948))) (node (node (node (lf 1335443) (lf 927848738507571264) (lf 1335443) (lf 1335443)) (node (lf 9076653868811560468630) (lf 14630469716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 990910671653404760) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 1098989367538040892) (lf 3162371) (lf 3162371))) (node (node (lf 1187983) (lf 702640712344371216) (lf 1187983) (lf 1187983)) (node (lf 11953940561512599404548) (lf 122604673794056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 7748515291257270468616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3211591)) (node (node (lf 14832378013) (lf 136349911810076) (lf 14832378013) (lf 14832378013)) (node (lf 7583948877) (lf 1004413778718703654) (lf 7583948877) (lf 7583948877)) (node (lf 13724918087124272316500) (lf 990910671452045332) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3252619)) (node (node (lf 1342130966160039946) (lf 102266661666874) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9076798002144061472918) (lf 12818677820) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 9002839868166017318962) (lf 16980599019) (lf 16980599019)) (lf 1116982328255512604))) (node (node (node (lf 9597689991) (lf 1335392) (lf 9597689991) (lf 9597689991)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 127556167499880) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 9002920942854914785348) (lf 3326229) (lf 3326229))) (node (node (lf 1243008891726479364) (lf 105562780467216) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1035941177349128326) (lf 1044909887320743944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 1044909887589253128) (lf 16846250187) (lf 16846250187)) (lf 3195219)) (node (node (lf 1564827) (lf 1474600) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222141603906) (lf 12818284586) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1098969576328478758) (lf 8121147479) (lf 8121147479)) (lf 3473791)) (node (node (lf 16174669969) (lf 1080976072835465292) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 1044942878508122180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 909828284765143096) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214464729134))) (node (node (node (lf 79174032212100) (lf 1135019267223158860) (lf 79174032212100) (lf 79174032212100)) (node (lf 1423205656265465914) (lf 1135020364117213262) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852597349) (lf 972852292208459784) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 9002956974950468698186) (lf 3244331) (lf 3244331))) (node (node (lf 14564139159) (lf 8855355968876922372112) (lf 14564139159) (lf 14564139159)) (node (lf 8634058124478226456770) (lf 107758515421204) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 1098976173398310932) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 1581217) (lf 1135009369000722472) (lf 1581217) (lf 1581217)) (node (lf 51132995625029) (lf 882810542271004722) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 909818389160493094) (lf 66528306077753) (lf 66528306077753)) (lf 10939924496)) (node (node (lf 133602945179827) (lf 105565599039546) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555817045) (lf 1044957722384859206) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 8560181064089500958776) (lf 974943) (lf 974943)) (lf 117660831875158)))) (node (node (node (node (lf 1106053) (lf 927843788759089210) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855654) (lf 13690994764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 105181121531399715726917660) (lf 972892974609006674) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034785) (lf 909834881834975292) (lf 8658034785) (lf 8658034785))) (node (node (lf 3154255887) (lf 1135026963804553306) (lf 3154255887) (lf 3154255887)) (node (lf 1597507) (lf 12818571284) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 7748461248061741924360) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 14698111123) (lf 1135006072613863452) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 134148203995156) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 990899676335603732) (lf 16443662547) (lf 16443662547)) (lf 3195245)) (node (node (lf 2751782921) (lf 1135043453861691432) (lf 2751782921) (lf 2751782921)) (node (lf 103367511432038939215151126) (lf 1004418177973239864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 101159096746026) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 918823944650850332))) (node (node (node (lf 73733) (lf 105564055797824) (lf 73733) (lf 73733)) (node (lf 66524279136297) (lf 16912449620) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 118754504335448) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 1098993765584617532) (lf 3252619) (lf 3252619))) (node (node (lf 10805715081) (lf 9664004112) (lf 10805715081) (lf 10805715081)) (node (lf 112163408068740) (lf 891817738707189768) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803301) (lf 882780301003620360) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 778273) (lf 918820092333621276) (lf 778273) (lf 778273)) (node (lf 7583948817) (lf 1004421475300212774) (lf 7583948817) (lf 7583948817)) (node (lf 136905641320629) (lf 1044956066809085972) (lf 136905641320629) (lf 136905641320629)) (lf 3506553)) (node (node (lf 61026049810471) (lf 105565196550208) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882133) (lf 1004411581708681284) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 1098976173398392882) (lf 16846315707) (lf 16846315707)) (lf 13087703080))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (node (lf 67623924883483) (lf 963882476215369804) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925351) (lf 1099005860212703327) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007))) (node (node (lf 1237015) (lf 112159850332176) (lf 1237015) (lf 1237015)) (node (lf 50033081294923) (lf 1098983321566609416) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408036) (lf 91263491948564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3408215)) (node (node (lf 1826967) (lf 138550545711144) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222074355730) (lf 111063492804650) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 8117369124431514189862) (lf 7986667575) (lf 7986667575)) (lf 10939293736)) (node (node (lf 16174817425) (lf 131953475846240) (lf 16174817425) (lf 16174817425)) (node (lf 121510733439131) (lf 107759388057668) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 101162318004280) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 107214061436974))) (node (node (node (lf 9814001136677396004875) (lf 963883583041880142) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 532543) (lf 8855419053356566134862) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1098953083653881864) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 9002984000946279481426) (lf 3457327) (lf 3457327))) (node (node (lf 14564139145) (lf 1080943082923098128) (lf 14564139145) (lf 14564139145)) (node (lf 8634058124478159274122) (lf 122609103093780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 972878680487821332) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 160535408869380) (lf 105558753935400) (lf 160535408869380) (lf 160535408869380)) (node (lf 46734814781461) (lf 1004411580500721714) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643491687329514818043960) (lf 91266713354278) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 927848735286345744)) (node (node (lf 8929043885775664726162) (lf 136351925076026) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398294605) (lf 1099000917913403462) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105583) (lf 8560199078488010473528) (lf 2105583) (lf 2105583)) (lf 138551552802940)))) (node (node (node (node (lf 1597573) (lf 107214866743354) (lf 1597573) (lf 1597573)) (node (lf 135802102669491) (lf 13825114190) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053652125) (lf 1044950569250971730) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657838145) (lf 1044942872669356092) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892722831) (lf 136350381572192) (lf 13892722831) (lf 13892722831)) (node (lf 680003) (lf 105012487421960) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 828737105475076104) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 131405532717199) (lf 1004400584578973734) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1098987168514752532) (lf 16846315731) (lf 16846315731)) (lf 3342701)) (node (node (lf 3825541129) (lf 113261375242286) (lf 3825541129) (lf 3825541129)) (node (lf 119311441748119) (lf 1098979471933562936) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302006923448) (lf 1044936275599491114) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 89620667334684))) (node (node (node (lf 565253) (lf 1135012670153392192) (lf 565253) (lf 565253)) (node (lf 12416639157) (lf 14630518874) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 1099000919121363032) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 1044956066809086012) (lf 3211529) (lf 3211529))) (node (node (lf 3422740499) (lf 98965710962704) (lf 3422740499) (lf 3422740499)) (node (lf 12027736550504854511682) (lf 1004413776705437704) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355080093924) (lf 7969903241739952013320) (lf 136355080093924) (lf 136355080093924)) (lf 3293515)) (node (node (lf 86441664369572614215221262) (lf 85768350105628) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7584096273) (lf 1044926379995160614) (lf 7584096273) (lf 7584096273)) (node (lf 136905641205941) (lf 801731996492840998) (lf 136905641205941) (lf 136905641205941)) (lf 3375485)) (node (node (lf 11745419407) (lf 13825900622) (lf 11745419407) (lf 11745419407)) (node (lf 1549291054346977364) (lf 945863686705791044) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9298289549712696230074) (lf 9002902918560800620594) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107215269134376))) (node (node (node (lf 13356032135) (lf 112161125466188) (lf 13356032135) (lf 13356032135)) (node (lf 137451705688242) (lf 8043744298613848326220) (lf 137451705688242) (lf 137451705688242)) (node (lf 1990891) (lf 134155384815724) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9002983993249698086980) (lf 3195173) (lf 3195173))) (node (node (lf 1499287) (lf 119856431841296) (lf 1499287) (lf 1499287)) (node (lf 99740291233317385855918146) (lf 122606686879764) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314358860) (lf 990883183660941332) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3211609)) (node (node (lf 4362346525) (lf 864793387331960872) (lf 4362346525) (lf 4362346525)) (node (lf 981902380672499858) (lf 120959097602090) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 7231952430489609371686) (lf 16712130743) (lf 16712130743)) (lf 878287698908119056)) (node (node (lf 63225878470707) (lf 105565330604086) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 1099000917779185732) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896988) (lf 7748515317645549535288) (lf 140754468896988) (lf 140754468896988)) (lf 102266662314042))) (node (node (node (lf 13624270987) (lf 1135020368882270286) (lf 13624270987) (lf 13624270987)) (node (lf 1581247) (lf 1080981565829988436) (lf 1581247) (lf 1581247)) (node (lf 827461) (lf 7969741112153366380552) (lf 827461) (lf 827461)) (node (lf 3227955) (lf 1098993765584830546) (lf 3227955) (lf 3227955))) (node (node (lf 118759605059720) (lf 10469310492) (lf 118759605059720) (lf 118759605059720)) (node (lf 7315497035) (lf 118760074313748) (lf 7315497035) (lf 7315497035)) (node (lf 7584194665) (lf 1098979471933243412) (lf 7584194665) (lf 7584194665)) (lf 3195235)) (node (node (lf 30239724216359) (lf 13690830888) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133264076821) (lf 972882534818578482) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554745) (lf 8560172046994641551398) (lf 136905775554745) (lf 136905775554745)) (lf 981891930814890000)) (node (node (lf 12349513906) (lf 113262583201856) (lf 12349513906) (lf 12349513906)) (node (lf 68725718605853) (lf 1004421477716131914) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 8117513249515194957880) (lf 2056431) (lf 2056431)) (lf 918834390481076278))))) (node (node (node (node (node (lf 90117) (lf 107214598307894) (lf 90117) (lf 90117)) (node (lf 16376070325) (lf 136352327729216) (lf 16376070325) (lf 16376070325)) (node (lf 53332555702301) (lf 1044957722653294666) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 9002983986652628320312) (lf 1958111) (lf 1958111))) (node (node (lf 1286289) (lf 138551552344148) (lf 1286289) (lf 1286289)) (node (lf 11806208975238779568160) (lf 138546787385428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 828737101985300488) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 1099005860212736104) (lf 3506487) (lf 3506487))) (node (node (lf 6107144219) (lf 1134992876326158364) (lf 6107144219) (lf 6107144219)) (node (lf 7315628109) (lf 127556167467028) (lf 7315628109) (lf 7315628109)) (node (lf 7852679251) (lf 118753161871380) (lf 7852679251) (lf 7852679251)) (lf 3539303)) (node (node (lf 127005875298439) (lf 786472) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132995510293) (lf 1098983324385181746) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 9002983976757023670310) (lf 141303956283577) (lf 141303956283577)) (lf 107212853018652))) (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 136353267253326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297830044) (lf 1098993770618060882) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249018049) (lf 990902974870536252) (lf 17249018049) (lf 17249018049))) (node (node (lf 7600842263877932630150) (lf 810733704497561616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 122604673646600) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 74774038937608) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 10478164982626875818004) (lf 119857237147676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1071978770998018190) (lf 1004410480183771174) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 990907372917112852) (lf 68727597867093) (lf 68727597867093)) (lf 3277173)) (node (node (lf 58827831894059) (lf 864791196093382710) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571270) (lf 118753631862844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332411) (lf 107759387836458) (lf 8255332411) (lf 8255332411)) (lf 107212853477404))) (node (node (node (lf 2617319431) (lf 1597524) (lf 2617319431) (lf 2617319431)) (node (lf 16711622837) (lf 16643981408) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 122610311331932) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 7969885260326791331908) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 837748701165731856) (lf 14161240211) (lf 14161240211)) (node (lf 118211393151111) (lf 990866691188293640) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 9002983960264349253640) (lf 7315742763) (lf 7315742763)) (lf 3293521)) (node (node (lf 1826977) (lf 1134992876326617116) (lf 1826977) (lf 1826977)) (node (lf 50033618231379) (lf 1099000915765919782) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980596) (lf 945847186716180518) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3359103)) (node (node (lf 1433745) (lf 16644472952) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 990899682979577924) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 1098976173398786098) (lf 68727329235005) (lf 68727329235005)) (lf 13087014952))) (node (node (node (lf 9740061023700435124228) (lf 112163273048140) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 68723570860061) (lf 963883575726997582) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 891787497707831304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1098986069003436100) (lf 3162407) (lf 3162407))) (node (node (lf 14429642887) (lf 7600977371862391160848) (lf 14429642887) (lf 14429642887)) (node (lf 120410416455883) (lf 105015708942356) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 4026875924) (lf 16175194347) (lf 16175194347)) (lf 3490139)) (node (node (lf 1319069) (lf 102261024309288) (lf 1319069) (lf 1319069)) (node (lf 48933972369477) (lf 134153237332010) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 828753598149492774) (lf 16577650871) (lf 16577650871)) (lf 878304191582781456)) (node (node (lf 1378164162030886930) (lf 131953610063926) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029609626) (lf 1004423676470984774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9002893914660080746552) (lf 1007727) (lf 1007727)) (lf 112163273736268)))) (node (node (node (node (lf 155655) (lf 12483584058) (lf 155655) (lf 155655)) (node (lf 30239992635415) (lf 113263388508236) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1098989367538212938) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 1044936275868319800) (lf 8658067553) (lf 8658067553))) (node (node (lf 1679493) (lf 119857706958938) (lf 1679493) (lf 1679493)) (node (lf 11806492703664705568800) (lf 1135024762163822678) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108203214782563847118569510) (lf 828737102253850632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3277117)) (node (node (lf 12550643867) (lf 918833290499686428) (lf 12550643867) (lf 12550643867)) (node (lf 14832738507) (lf 7248535572) (lf 14832738507) (lf 14832738507)) (node (lf 7718199347) (lf 134148203708436) (lf 7718199347) (lf 7718199347)) (lf 3309929)) (node (node (lf 1035927981061849222) (lf 1080977167783411752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106587207) (lf 882806688410271800) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185305) (lf 9003056034351061729318) (lf 141303956185305) (lf 141303956185305)) (lf 864780749122306076))) (node (node (node (lf 1597587) (lf 105564055699520) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 786516) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1004423677678944344) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 972892974139195452) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 702640713149677584) (lf 10805715081) (lf 10805715081)) (node (lf 11953940565910645915652) (lf 882810539452432392) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 7969876220142187741192) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227975)) (node (node (lf 120957017759898) (lf 138548935098396) (lf 120957017759898) (lf 120957017759898)) (node (lf 5302231057) (lf 945860936248999974) (lf 5302231057) (lf 5302231057)) (node (lf 13724936101522781798484) (lf 1044953867785797652) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3375481)) (node (node (lf 1342130966965346314) (lf 1135009372759359546) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 9076798001593970114710) (lf 134153237332028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 990889780730888242) (lf 16980599003) (lf 16980599003)) (lf 1134996726765027356))) (node (node (node (lf 10134560903) (lf 1597536) (lf 10134560903) (lf 10134560903)) (node (lf 33539064487979) (lf 138555109113976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 127550597431391) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7969939303522319876164) (lf 3375389) (lf 3375389))) (node (node (lf 1243039678052057092) (lf 864770298930003984) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1035945575395639430) (lf 1044957718224109576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 137454927306954) (lf 9003056017858387312648) (lf 137454927306954) (lf 137454927306954)) (lf 3227987)) (node (node (lf 1826971) (lf 12080283688) (lf 1826971) (lf 1826971)) (node (lf 102157552558725185994768402) (lf 107764957872170) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 801731997163995174) (lf 8121147447) (lf 8121147447)) (lf 3506559)) (node (node (lf 1581201) (lf 1135019268364009548) (lf 1581201) (lf 1581201)) (node (lf 104576584825607806998102042) (lf 1044942872669577284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672121417788) (lf 972878680487854136) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 11678277678))) (node (node (node (lf 1138699) (lf 1135019264605519939) (lf 1138699) (lf 1138699)) (node (lf 1423205656064114716) (lf 963883576398102606) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258181) (lf 990866690986377224) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 9003002010946742485066) (lf 3260715) (lf 3260715))) (node (node (lf 12416458889) (lf 9298077826646756917264) (lf 12416458889) (lf 12416458889)) (node (lf 8043708269824413548682) (lf 122608700391444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 882806686598234132) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 1368227) (lf 12885426216) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 882803389875388466) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305946681) (lf 972868784883204134) (lf 66528305946681) (lf 66528305946681)) (lf 13087408144)) (node (node (lf 102816485367955) (lf 864793389479493690) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332555817037) (lf 108864469827654) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457138689183988937637950) (lf 9002902921859335503928) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 12080930912)))) (node (node (node (node (lf 1138821) (lf 927848738104918074) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407855638) (lf 131955086458956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 1004421478253002834) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034753) (lf 945863679390810172) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154239499) (lf 1135026965952036954) (lf 3154239499) (lf 3154239499)) (node (lf 565315) (lf 12818571306) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 7969822176946659196936) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 12550627467) (lf 102265050841116) (lf 12550627467) (lf 12550627467)) (node (lf 5302214727) (lf 134155384815636) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 1044942872669356052) (lf 16443662515) (lf 16443662515)) (lf 3244397)) (node (node (lf 7046766631) (lf 837765193840148526) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215052822) (lf 1004423675531460664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360888) (lf 882806686598234154) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 918841536836894748))) (node (node (node (lf 4630585349) (lf 1080969474624847936) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023593) (lf 14362083414) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 122610042896472) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 990910671452045372) (lf 3285391) (lf 3285391))) (node (node (lf 1204243) (lf 864790094165835792) (lf 1204243) (lf 1204243)) (node (lf 125357547602052) (lf 1004411577682149384) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 9002893888271801679880) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 221207) (lf 9298077833243826683932) (lf 221207) (lf 221207)) (node (lf 7584096333) (lf 990896932522786854) (lf 7584096333) (lf 7584096333)) (node (lf 139104664576181) (lf 1098999263142838292) (lf 139104664576181) (lf 139104664576181)) (lf 3539321)) (node (node (lf 61026049810447) (lf 105565196648512) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769431) (lf 909834889686761540) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 7969876243231931924530) (lf 16846250203) (lf 16846250203)) (lf 102265520603176))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124558541550665754) (lf 981896874993287244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1099005867393450088) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 8117540277710028996676) (lf 3473695) (lf 3473695))) (node (node (lf 5838921751) (lf 113259361976336) (lf 5838921751) (lf 5838921751)) (node (lf 58829040082955) (lf 1098953083654496264) (lf 58829040082955) (lf 58829040082955)) (node (lf 13429734148749317144652) (lf 882796790993436692) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3424599)) (node (node (lf 1564815) (lf 12214255656) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 115461539381290) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 801732000385220646) (lf 16712130803) (lf 16712130803)) (lf 112161125400643)) (node (node (lf 131954281660560) (lf 138550545711200) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139083) (lf 122608700719172) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946164) (lf 1098979471933276216) (lf 140754468946164) (lf 140754468946164)) (lf 1080971124630487086))) (node (node (node (lf 1171595) (lf 981897981551394894) (lf 1171595) (lf 1171595)) (node (lf 516155) (lf 1080977167783559246) (lf 516155) (lf 516155)) (node (lf 893029) (lf 6789149491433807593480) (lf 893029) (lf 893029)) (node (lf 3506479) (lf 8560280157574954451026) (lf 3506479) (lf 3506479))) (node (node (lf 101165808402568) (lf 819740897712603164) (lf 101165808402568) (lf 101165808402568)) (node (lf 1679437) (lf 115461539381268) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 990893079265738772) (lf 16040714415) (lf 16040714415)) (lf 3490145)) (node (node (lf 160535408869380) (lf 105559559241768) (lf 160535408869380) (lf 160535408869380)) (node (lf 64327135158293) (lf 909832140035276850) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445145505848) (lf 1098969576328626214) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212048072720)) (node (node (lf 8929061900174174208146) (lf 138550948364346) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 945866978798223434) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 909828287046959160) (lf 2105567) (lf 2105567)) (lf 837769597188259894)))) (node (node (node (node (lf 1138823) (lf 1080966176089964602) (lf 1138823) (lf 1138823)) (node (lf 101717107859607) (lf 117661569302606) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944780) (lf 1044957723190165586) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 107759387836476) (lf 17249050873) (lf 17249050873))) (node (node (lf 13892706443) (lf 136352529055840) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 74773166194696) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 9002839845076273135624) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 131405532684431) (lf 860288695038050342) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 945866977925742612) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 7046897705) (lf 11677630510) (lf 7046897705) (lf 7046897705)) (node (lf 135804250415303) (lf 107764957872188) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 127550328635434) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 107212853379100))) (node (node (node (lf 1122437) (lf 13691543628) (lf 1122437) (lf 1122437)) (node (lf 136901614297269) (lf 131956025983066) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 1044956066809110620) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 1098999263142838332) (lf 3293449) (lf 3293449))) (node (node (lf 5570453523) (lf 1080962876280012816) (lf 5570453523) (lf 5570453523)) (node (lf 12027664488512300269574) (lf 945860934235734024) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549880550) (lf 909801898767892488) (lf 136355549880550) (lf 136355549880550)) (lf 3178833)) (node (node (lf 1319067) (lf 1134992876326518812) (lf 1319067) (lf 1319067)) (node (lf 1513271053890732108) (lf 1044957720237375526) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 139104664461493) (lf 828753594659717158) (lf 139104664461493) (lf 139104664461493)) (lf 3391869)) (node (node (lf 16040452263) (lf 1474644) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297302) (lf 945863680263340100) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2072701) (lf 9002920932959310135346) (lf 2072701) (lf 2072701)) (lf 1597480))) (node (node (node (lf 7305658333200028598407) (lf 112163272949836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1126004372998078618) (lf 981896875395989580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925283) (lf 747672307484491784) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 8560280149878373056580) (lf 3227941) (lf 3227941))) (node (node (lf 1761431) (lf 9664462864) (lf 1761431) (lf 1761431)) (node (lf 99739700883462732043010058) (lf 12818137108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 1044926379994693652) (lf 7584211023) (lf 7584211023)) (lf 3277145)) (node (node (lf 6509830173) (lf 12482723880) (lf 6509830173) (lf 6509830173)) (node (lf 1089988771729391762) (lf 122610311200810) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 7305739406784581795878) (lf 16577880279) (lf 16577880279)) (lf 89619861667856)) (node (node (lf 63225610002451) (lf 864791189650931766) (lf 63225610002451) (lf 63225610002451)) (node (lf 120410684874907) (lf 909835982755938374) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 7969876246530466807864) (lf 1056887) (lf 1056887)) (lf 105565197197376))) (node (node (node (lf 13624369291) (lf 119857706909780) (lf 13624369291) (lf 13624369291)) (node (lf 1564859) (lf 119853210615892) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 8117315064743311228936) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 9003002018643323879512) (lf 3277107) (lf 3277107))) (node (node (lf 972878685320429704) (lf 918820090991149084) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 59928551710789) (lf 118753631862804) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 107756703416340) (lf 16175194345) (lf 16175194345)) (lf 3228003)) (node (node (lf 30239724199943) (lf 13825065000) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327403610181) (lf 990896933328093234) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456473) (lf 9002893904764476096550) (lf 136905775456473) (lf 136905775456473)) (lf 89619862126608)) (node (node (lf 134152768102578) (lf 12885590080) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555767885) (lf 990902975072010314) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056415) (lf 9002956965054864048184) (lf 2056415) (lf 2056415)) (lf 918841538581725238))))) (node (node (node (node (node (lf 155653) (lf 1080963977066709046) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 111063493083210) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 8560280143281303289912) (lf 1958079) (lf 1958079))) (node (node (lf 13758603409) (lf 117658683703382) (lf 13758603409) (lf 13758603409)) (node (lf 11806492703664705601592) (lf 981902372954128470) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 74770817564680) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 6107389979) (lf 837768497206870044) (lf 6107389979) (lf 6107389979)) (node (lf 59929625468997) (lf 127550328922132) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 120952453562388) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 819750800901554310) (lf 16107044904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045589) (lf 1099000916571226162) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641238745) (lf 8560280133385698639910) (lf 136905641238745) (lf 136905641238745)) (lf 98966986522652))) (node (node (node (lf 1335435) (lf 918839888039215168) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 138552290541646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1098993765584724050) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 1044946171204288572) (lf 17248952513) (lf 17248952513))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 1187857) (lf 1187857)) (node (lf 11953940565911115702338) (lf 860285394489851912) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108807751488355205487820840) (lf 7305793433487435923464) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342661)) (node (node (lf 10478164998020239958042) (lf 10469769244) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8781650092016033906830) (lf 1004411579695415334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 1044950569250865172) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309941)) (node (node (lf 1342104577880973322) (lf 864793395116638266) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8191327264458147414166) (lf 127556167467068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 7231952437086679138354) (lf 8255135803) (lf 8255135803)) (lf 1080953531236483100))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (node (lf 16711688377) (lf 16912449632) (lf 16711688377) (lf 16711688377)) (node (lf 13060808272824844976194) (lf 1098999263142862940) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3277077) (lf 7969903274725300846660) (lf 3277077) (lf 3277077))) (node (node (lf 14161436819) (lf 8043618164838932889616) (lf 14161436819) (lf 14161436819)) (node (lf 1035945575865442498) (lf 1004423672310235144) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 8560280116893024223240) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 1269911) (lf 100067638165544) (lf 1269911) (lf 1269911)) (node (lf 63228026216531) (lf 105015306240042) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982748852) (lf 990883183660974118) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3383707)) (node (node (lf 1974447) (lf 16912908412) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961290) (lf 990899676537126980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 882806686598266936) (lf 68726792364093) (lf 68726792364093)) (lf 131952334995496))) (node (node (node (lf 9740061023700435124228) (lf 1080976068271767619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 68723839311901) (lf 981897974504915022) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 909801896485748744) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 1098987168515063878) (lf 3424553) (lf 3424553))) (node (node (lf 14429905047) (lf 918813494458548240) (lf 14429905047) (lf 14429905047)) (node (lf 129206509478091) (lf 12818284564) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 134148203560980) (lf 16175194343) (lf 16175194343)) (lf 3539291)) (node (node (lf 12953329821) (lf 1080966172666970152) (lf 12953329821) (lf 12953329821)) (node (lf 64327403610195) (lf 860288695843356722) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 9002839861568947552294) (lf 2039929) (lf 2039929)) (lf 864780748316999696)) (node (node (lf 102816619602099) (lf 136351656640566) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956382669815962) (lf 1044943978019749958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 7453376419664914595896) (lf 1007711) (lf 1007711)) (lf 113262785364046)))) (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 65424633258023) (lf 13690896460) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 1099000918181838922) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 9003056044246666379320) (lf 8658067521) (lf 8658067521))) (node (node (lf 1679517) (lf 119859854442586) (lf 1679517) (lf 1679517)) (node (lf 17248559289) (lf 1080983764853325914) (lf 17248559289) (lf 17248559289)) (node (lf 16040927463) (lf 7231952413996934955016) (lf 16040927463) (lf 16040927463)) (lf 3350935)) (node (node (lf 14698127515) (lf 98966516170780) (lf 14698127515) (lf 14698127515)) (node (lf 14832738501) (lf 14966161428) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 945863679390810132) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 8486322024707295297670) (lf 6443139112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215151174) (lf 1004410481391730744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 1098969576329019430) (lf 141303956185273) (lf 141303956185273)) (lf 10940022812))) (node (node (node (lf 7158066364012550996100) (lf 963875884313002048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558569) (lf 16107044948) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 1044957723592818776) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 990907372917112892) (lf 3219847) (lf 3219847))) (node (node (lf 1187977) (lf 9150287701274697891856) (lf 1187977) (lf 1187977)) (node (lf 97926681115943859833552900) (lf 882780300131205128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028456) (lf 8117450172732132589576) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260743)) (node (node (lf 270359) (lf 918820091528314908) (lf 270359) (lf 270359)) (node (lf 7584096335) (lf 1004418176765280294) (lf 7584096335) (lf 7584096335)) (node (lf 13724936103172250566740) (lf 118754504278036) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3424633)) (node (node (lf 1433647) (lf 12886376512) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 891820491177246788) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1044932977064640562) (lf 16980598971) (lf 16980598971)) (lf 1135014318951071772))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 32439015923739) (lf 927853679867445324) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 127558314983528) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8117513256112264724548) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046450943836164) (lf 864770299735310352) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466157489704943750) (lf 105012488142856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 1098953083654602760) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)) (node (node (lf 1237135) (lf 117659824472104) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 107758515421226) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 7231925408891845099558) (lf 7986896951) (lf 7986896951)) (lf 89619861889040)) (node (node (lf 1974465) (lf 138550545711188) (lf 1974465) (lf 1974465)) (node (lf 121510733439179) (lf 1044957722250641476) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 990893079265771576) (lf 139105067245789) (lf 139105067245789)) (lf 13087653934))) (node (node (node (lf 2885902347) (lf 1135019269370642508) (lf 2885902347) (lf 2885902347)) (node (lf 1423205656265465884) (lf 8855401038958056620110) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 860261) (lf 1044909887320129544) (lf 860261) (lf 860261)) (node (lf 3309867) (lf 1098989367538319434) (lf 3309867) (lf 3309867))) (node (node (lf 14563942537) (lf 927820694518611984) (lf 14563942537) (lf 14563942537)) (node (lf 8634004080183119200394) (lf 122608834625556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 909828284765110292) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 1466531) (lf 918839882200645672) (lf 1466531) (lf 1466531)) (node (lf 51132995624981) (lf 1004410480989077554) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 990883183661121574) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 918823943845543952)) (node (node (lf 6863008549520194945170) (lf 12483035194) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057755) (lf 108858899685446) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 7969903268128231079992) (lf 2105595) (lf 2105595)) (lf 131953476264048)))) (node (node (node (node (lf 1204357) (lf 981886984287633466) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123407757334) (lf 136353133035596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733389981) (lf 1004423677276291154) (lf 121510733389981) (lf 121510733389981)) (node (lf 8657969249) (lf 972885277557686332) (lf 8657969249) (lf 8657969249))) (node (node (lf 3154239495) (lf 131952334995552) (lf 3154239495) (lf 3154239495)) (node (lf 581699) (lf 107764958093380) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8117396129536604045320) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 14698111115) (lf 8043618171436002656284) (lf 14698111115) (lf 14698111115)) (node (lf 131405532717255) (lf 105014500868134) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 107759387836436) (lf 16577880275) (lf 16577880275)) (lf 3260781)) (node (node (lf 57728185999399) (lf 105564793733166) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311441748167) (lf 1044940129259290680) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 909828284765110314) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 927831143905607708))) (node (node (node (lf 172037) (lf 1080971125838446656) (lf 172037) (lf 172037)) (node (lf 1405189058262908968) (lf 131955757547606) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6510321753) (lf 1098997069152944216) (lf 6510321753) (lf 6510321753)) (node (lf 3318163) (lf 1044953867785797692) (lf 3318163) (lf 3318163))) (node (node (lf 3422724115) (lf 12080775184) (lf 3422724115) (lf 3422724115)) (node (lf 1026932878448541828) (lf 909832137216704520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 7969885227341442498568) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195211)) (node (node (lf 221199) (lf 8043708243428550230044) (lf 221199) (lf 221199)) (node (lf 6510190609) (lf 1004423674323501094) (lf 6510190609) (lf 6510190609)) (node (lf 139104933028069) (lf 1099005860212703252) (lf 139104933028069) (lf 139104933028069)) (lf 3187075)) (node (node (lf 11142112669538808283150) (lf 1135012671294242880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769429) (lf 909834883244310596) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 882803390747803698) (lf 16846250171) (lf 16846250171)) (lf 107214866432040))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (node (lf 94905178124558541550600218) (lf 112156629172300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 134153237332076) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8560262135479863541828) (lf 3490079) (lf 3490079))) (node (node (lf 1237139) (lf 9664364560) (lf 1237139) (lf 1237139)) (node (lf 50033081278475) (lf 1099000913752653832) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408012) (lf 945847186716147732) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3490135)) (node (node (lf 8191210140627507527822) (lf 100062001020968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953375891) (lf 118760074313770) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 9002812839971183280166) (lf 16712130791) (lf 16712130791)) (lf 10939531331)) (node (node (lf 1466419) (lf 7527109351664846848054) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 1098986074036666436) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946140) (lf 7305793459875714990136) (lf 140754468946140) (lf 140754468946140)) (lf 100067639058486))) (node (node (node (lf 1269899) (lf 113262784675918) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 981902372551442516) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 747672308961034248) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 9003002015344788996178) (lf 3522863) (lf 3522863))) (node (node (lf 118757994446984) (lf 837755296490520604) (lf 118757994446984) (lf 118757994446984)) (node (lf 5167996997) (lf 115455096930324) (lf 5167996997) (lf 5167996997)) (node (lf 8855513644349823500462) (lf 1044936275599491092) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 19596607492) (lf 1080969471201902632) (lf 19596607492) (lf 19596607492)) (node (lf 51133264076869) (lf 945860937054306354) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955257345633878072) (lf 7748515307749944885286) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963877532305375248)) (node (node (lf 8929061901273685835922) (lf 1135009369001033786) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1004418179181199434) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 9002920936257845018680) (lf 2105535) (lf 2105535)) (lf 864791194952532022)))) (node (node (node (node (lf 1204359) (lf 1135009371618508858) (lf 1204359) (lf 1204359)) (node (lf 135802102669479) (lf 119860592590926) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510666272924) (lf 115461539594322) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 1098986069003108412) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745222791) (lf 138549404860512) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 860278797419986952) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 882780298319200264) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 33537319477269) (lf 864776896805077020) (lf 33537319477269) (lf 33537319477269)) (node (lf 1071978770998051014) (lf 105014501015590) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 972888576092618772) (lf 16309182643) (lf 16309182643)) (lf 3482023)) (node (node (lf 7046766601) (lf 11677728814) (lf 7046766601) (lf 7046766601)) (node (lf 119311441649815) (lf 107758515421244) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 7248248874) (lf 2056315) (lf 2056315)) (lf 963859940924637212))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 136354072559706) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1044957723861254236) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 127550597431356) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1135006071808557072) (lf 12013723795) (lf 12013723795)) (node (lf 12027736546106338197510) (lf 1004418174752014344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880548) (lf 9002920909869565952008) (lf 136355549880548) (lf 136355549880548)) (lf 3211601)) (node (node (lf 1319063) (lf 963856088607408156) (lf 1319063) (lf 1319063)) (node (lf 1513262256589733904) (lf 105014501408806) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1135043461982863588) (lf 91263491981350) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479)) (node (node (lf 16040452239) (lf 14631207002) (lf 16040452239) (lf 16040452239)) (node (lf 16711885015) (lf 1004418178778546244) (lf 16711885015) (lf 16711885015)) (node (lf 68727732019261) (lf 9002956961756329164850) (lf 68727732019261) (lf 68727732019261)) (lf 112161125400616))) (node (node (node (lf 1122313) (lf 963882483530252364) (lf 1122313) (lf 1122313)) (node (lf 137451705688218) (lf 9298140910026889052236) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990851) (lf 828737101985120264) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 9003002007648207601732) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 99740291179273090748661770) (lf 14965620756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 91266713174036) (lf 7584210991) (lf 7584210991)) (lf 3342681)) (node (node (lf 4362346513) (lf 918836583665713192) (lf 4362346513) (lf 4362346513)) (node (lf 1089990970752647314) (lf 127556167467050) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 7969822193439333613606) (lf 16577880247) (lf 16577880247)) (lf 98966986424336)) (node (node (lf 63225878437907) (lf 113261912113206) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 1004418178912763974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 8117450199120411656248) (lf 1056879) (lf 1056879)) (lf 1474723))) (node (node (node (lf 1187979) (lf 10939531348) (lf 1187979) (lf 1187979)) (node (lf 1564855) (lf 1080983764853276756) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 9003056061838852423768) (lf 3309875) (lf 3309875))) (node (node (lf 118759605141640) (lf 85768349745180) (lf 118759605141640) (lf 118759605141640)) (node (lf 59929625469003) (lf 120959097602068) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952553) (lf 108856349261844) (lf 17248952553) (lf 17248952553)) (lf 3260771)) (node (node (lf 56628540203047) (lf 688168) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972254741) (lf 1004423675128807474) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 909818391442309158) (lf 136905775456441) (lf 136905775456441)) (lf 107212048171024)) (node (node (lf 134152768102578) (lf 119859653066816) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057749) (lf 1004423676739420234) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 8117540271112959230008) (lf 2056383) (lf 2056383)) (lf 927848737836482614))))) (node (node (node (node (node (lf 548869) (lf 1135007172595253302) (lf 548869) (lf 548869)) (node (lf 31339772796967) (lf 963875879816708160) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556749) (lf 111057922941002) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 990893080339775544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1679505) (lf 117660831187030) (lf 1679505) (lf 1679505)) (node (lf 96718788228421268288241696) (lf 1080981565830070358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 7231925392399170682888) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 10537361555) (lf 864790094971142172) (lf 10537361555) (lf 10537361555)) (node (lf 121509793849541) (lf 127558314950676) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896947) (lf 127550328635412) (lf 7986896947) (lf 7986896947)) (lf 3211625)) (node (node (lf 1035927981531652258) (lf 16643981352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327135043605) (lf 105015708975160) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 990883184735125542) (lf 136905641238713) (lf 136905641238713)) (lf 819744752848519196))) (node (node (node (lf 1597579) (lf 927847087293972544) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651826838) (lf 14362001492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1099000918718709842) (lf 794719) (lf 794719)) (node (lf 1157563659344281792) (lf 111057922768956) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1224996691971784712) (lf 85771570872336) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11953868503918561476612) (lf 860288693024784392) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 7453367386077380771848) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162439)) (node (node (lf 14832345243) (lf 131951865233436) (lf 14832345243) (lf 14832345243)) (node (lf 6510207053) (lf 909832139229970470) (lf 6510207053) (lf 6510207053)) (node (lf 13724936103172250681428) (lf 1098993765584617492) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3342709)) (node (node (lf 1342130966965370923) (lf 12483723322) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 9076798002144061571222) (lf 127550328922172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 7969822200036403380274) (lf 16980599027) (lf 16980599027)) (lf 1080971123422527516))) (node (node (node (lf 4765048839) (lf 14631329882) (lf 4765048839) (lf 4765048839)) (node (lf 1116998273120780468) (lf 136355548954736) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892581) (lf 1099000919389798492) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 8560199085085080240196) (lf 3293461) (lf 3293461))) (node (node (lf 945853788618670227) (lf 9150422809263519252496) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 963883583311200390) (lf 1044940126038065160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 9003001974662858768392) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 1269903) (lf 105565196386344) (lf 1269903) (lf 1269903)) (node (lf 50033618214931) (lf 105015708942378) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 91266713206822) (lf 2023543) (lf 2023543)) (lf 3408255)) (node (node (lf 16174817455) (lf 112162266415180) (lf 16174817455) (lf 16174817455)) (node (lf 104576584825608357357961242) (lf 1004423676336767044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 891813885987225656) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138549404860456))) (node (node (node (lf 1188972292462395396) (lf 1080976073842098252) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1423172670715281436) (lf 113256140800078) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7315726437) (lf 945830694041583624) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 7969939306820854759498) (lf 3162411) (lf 3162411))) (node (node (lf 12416376969) (lf 918813495263854608) (lf 12416376969) (lf 12416376969)) (node (lf 129207314800843) (lf 107764957872148) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 945853783786012692) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 1319057) (lf 1116994970222805032) (lf 1319057) (lf 1319057)) (node (lf 48933972369429) (lf 105015306321970) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 882796790993616934) (lf 66528306077785) (lf 66528306077785)) (lf 878307490117713936)) (node (node (lf 100617462112403) (lf 138550679928886) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810525) (lf 1044943972181205062) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 7969885253729721565240) (lf 974959) (lf 974959)) (lf 13087703124)))) (node (node (node (node (lf 9518817189505810874372) (lf 918836589504331834) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 65424633258007) (lf 119860458373196) (lf 65424633258007) (lf 65424633258007)) (node (lf 105181121531399715726983244) (lf 972892981051457618) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034801) (lf 1098979471933669432) (lf 8658034801) (lf 8658034801))) (node (node (lf 918820095555354756) (lf 1080983770423492698) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 1153027620231119008) (lf 1135026961187078234) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 7453313342881852227592) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 12550627475) (lf 98966516269084) (lf 12550627475) (lf 12550627475)) (node (lf 120960038027460) (lf 134153237331988) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 972885277557686292) (lf 16846332147) (lf 16846332147)) (lf 3178861)) (node (node (lf 3825541159) (lf 136347495694376) (lf 3825541159) (lf 3825541159)) (node (lf 103366625961301253300994070) (lf 945860937456959544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136904835801273) (lf 1098976173398310954) (lf 136904835801273) (lf 136904835801273)) (lf 13087506460))) (node (node (node (lf 1409359877) (lf 981890282822516800) (lf 1409359877) (lf 1409359877)) (node (lf 66524816023607) (lf 16643981396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 118760074477656) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 1044950569250865212) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 864770297587630096) (lf 1319057) (lf 1319057)) (node (lf 125358017388738) (lf 1004410478170505224) (lf 125358017388738) (lf 125358017388738)) (node (lf 136905372803303) (lf 8560172030501967134728) (lf 136905372803303) (lf 136905372803303)) (lf 3293511)) (node (node (lf 270351) (lf 8043699236229295472668) (lf 270351) (lf 270351)) (node (lf 6510206993) (lf 972882534013272102) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028083) (lf 1098997064119549972) (lf 139104933028083) (lf 139104933028083)) (lf 3449251)) (node (node (lf 25841409253391) (lf 918839889180065856) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348821) (lf 891820484734795844) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 97863783120946) (lf 16846315739) (lf 16846315739)) (lf 12080930856))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 67623924949035) (lf 8855365009061525962828) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1099005865245966440) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560235113882099269700) (lf 3490077) (lf 3490077))) (node (node (lf 1243039678521843716) (lf 9150449830861283524624) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1663051) (lf 122604674187272) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 828753594659684372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342675)) (node (node (lf 1564823) (lf 12080381992) (lf 1564823) (lf 1564823)) (node (lf 102158438020455122562727954) (lf 122608700391466) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 7453286337776762372134) (lf 7986798647) (lf 7986798647)) (lf 89620667195420)) (node (node (lf 1974417) (lf 1135026964945403994) (lf 1974417) (lf 1974417)) (node (lf 138003542139091) (lf 107764958199876) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 1044936275599523896) (lf 141304224719069) (lf 141304224719069)) (lf 927848737299611694))) (node (node (node (lf 5033517067) (lf 113262784577614) (lf 5033517067) (lf 5033517067)) (node (lf 1564735) (lf 981897974907617358) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 74774038609928) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8117540285406610391122) (lf 3359023) (lf 3359023))) (node (node (lf 14564139169) (lf 8855364976076177129488) (lf 14564139169) (lf 14564139169)) (node (lf 8634058123378647646346) (lf 111063492804628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 945857082320945172) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 19596607528) (lf 927847081589604392) (lf 19596607528) (lf 19596607528)) (node (lf 64327135158341) (lf 891817741525762098) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 1044926379994873894) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918841536031588368)) (node (node (lf 8929061901273753084066) (lf 131953878499386) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555816989) (lf 1098987168514957382) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 8117477220718175928376) (lf 2105591) (lf 2105591)) (lf 138550546030716)))) (node (node (node (node (lf 1335429) (lf 102265520914490) (lf 1335429) (lf 1335429)) (node (lf 101717107957927) (lf 138552156323916) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 1044950575089516626) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 990899676335603772) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301985295) (lf 131954482479200) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 12818677855) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 8560117987306438590472) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14698373275) (lf 837755299040804892) (lf 14698373275) (lf 14698373275)) (node (lf 113813078204559) (lf 860285396503117862) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 1098986069003108372) (lf 16577880243) (lf 16577880243)) (lf 3309933)) (node (node (lf 57727112241161) (lf 864786791604420654) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804250415315) (lf 105015709368376) (lf 135804250415315) (lf 135804250415315)) (node (lf 9187586568371679461560) (lf 972878680487821354) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 927848736091652124))) (node (node (node (lf 4630683653) (lf 1116998271643877440) (lf 4630683653) (lf 4630683653)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (node (lf 106390194929471084095537184) (lf 1098997064119607384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 1098997064119550012) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 918833289694380048) (lf 5570207763) (lf 5570207763)) (node (lf 1630279) (lf 909801897895477256) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 9002902895471056437256) (lf 131957033582820) (lf 131957033582820)) (lf 3244363)) (node (node (lf 778267) (lf 981870486714220572) (lf 778267) (lf 778267)) (node (lf 7583932433) (lf 1044940128051331110) (lf 7583932433) (lf 7583932433)) (node (lf 139104933028021) (lf 134148204101652) (lf 139104933028021) (lf 139104933028021)) (lf 3219847)) (node (node (lf 11142328850567594819598) (lf 13691682892) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12691900407449987498068) (lf 1004413780731969604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846119099) (lf 9002893911361545863218) (lf 16846119099) (lf 16846119099)) (lf 105564055535656))) (node (node (node (lf 13355901063) (lf 927853686511222860) (lf 13355901063) (lf 13355901063)) (node (lf 104466155454618) (lf 1135019264605585484) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892515) (lf 134148204101727) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 972885278900027460) (lf 3178789) (lf 3178789))) (node (node (lf 1237127) (lf 117657408552976) (lf 1237127) (lf 1237127)) (node (lf 58829174300683) (lf 105014500835348) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788191944845590604) (lf 972868784883023892) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3178841)) (node (node (lf 2214830097) (lf 1135007169977434152) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113218) (lf 122610042732586) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 828753594928267302) (lf 16712130775) (lf 16712130775)) (lf 734172510832263184)) (node (node (lf 32439284424723) (lf 837769591886659638) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139035) (lf 1098986069003329604) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105000128732) (lf 7453367412465659838520) (lf 139105000128732) (lf 139105000128732)) (lf 107214598996022))) (node (node (node (lf 1663115) (lf 1080977173353726030) (lf 1663115) (lf 1663115)) (node (lf 516143) (lf 117654187327572) (lf 516143) (lf 516143)) (node (lf 958565) (lf 7231871349203642138632) (lf 958565) (lf 958565)) (node (lf 3162419) (lf 9003056058540317540434) (lf 3162419) (lf 3162419))) (node (node (lf 118759605141654) (lf 864776894657396764) (lf 118759605141654) (lf 118759605141654)) (node (lf 6241755211) (lf 122609640030228) (lf 6241755211) (lf 6241755211)) (node (lf 1974385) (lf 101162317971476) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 1368103) (lf 1135012667535654952) (lf 1368103) (lf 1368103)) (node (lf 64327672078421) (lf 1004418177570586674) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554793) (lf 7969876236634862157862) (lf 136905775554793) (lf 136905775554793)) (lf 981874338628845584)) (node (node (lf 134702591025331) (lf 112163071557696) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398229021) (lf 972888576562495562) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 7969939296925250109496) (lf 2056439) (lf 2056439)) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 1135014320964337722) (lf 1335431) (lf 1335431)) (node (lf 135801968418983) (lf 13825212494) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 115455969452114) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 1044943972181000252) (lf 17249050817) (lf 17249050817))) (node (node (lf 13892706439) (lf 1117024659922944112) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 990866690986704904) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 51131384569877) (lf 113260167282716) (lf 51131384569877) (lf 51131384569877)) (node (lf 999912930287337614) (lf 882810541465698342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 1098989367538040852) (lf 2007157) (lf 2007157)) (lf 3178869)) (node (node (lf 10920940896786378440712) (lf 138550143057966) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804116164807) (lf 115461539381308) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 909834881834975274) (lf 8389615707) (lf 8389615707)) (lf 981874339434151964))) (node (node (node (lf 1613957) (lf 13825761358) (lf 1613957) (lf 1613957)) (node (lf 16711622839) (lf 138553095848026) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 120959097733212) (lf 876647) (lf 876647)) (node (lf 3457291) (lf 1099005860212703292) (lf 3457291) (lf 3457291))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504384708614) (lf 972852292678778888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 9002956938666584981512) (lf 1925227) (lf 1925227)) (lf 3244369)) (node (node (lf 1319055) (lf 981870487116922908) (lf 1319055) (lf 1319055)) (node (lf 1513271053890732048) (lf 1098983323579875366) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1135043461982863540) (lf 882796790993469478) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441021)) (node (node (lf 1071961176664227982) (lf 1474656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644776150) (lf 972885278027612228) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366109) (lf 9002983983354093436978) (lf 68727329366109) (lf 68727329366109)) (lf 119857706909736))) (node (node (node (lf 22541129293831) (lf 981896879892283468) (lf 22541129293831) (lf 22541129293831)) (node (lf 35738222026781) (lf 1080976068271931468) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 74770817384456) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 1044942872938086468) (lf 3309861) (lf 3309861))) (node (node (lf 14429642899) (lf 136349106503696) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233316286277107722) (lf 105015306240020) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927727) (lf 1098969576328445972) (lf 7449927727) (lf 7449927727)) (lf 3359067)) (node (node (lf 6509830161) (lf 102260219002920) (lf 6509830161) (lf 6509830161)) (node (lf 8929206034056095482002) (lf 127550328922154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 8117396146029278461990) (lf 16577781975) (lf 16577781975)) (lf 819744752043212816)) (node (node (lf 1378133375436873746) (lf 12214501430) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8191345281055680184474) (lf 1004421477447696454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 8560172056890246201400) (lf 1056863) (lf 1056863)) (lf 1597620))) (node (node (node (lf 1286283) (lf 13087014996) (lf 1286283) (lf 1286283)) (node (lf 1564847) (lf 1135026961187029076) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 747672312182259720) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1098997064119713880) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 1080949679992406044) (lf 1269787) (lf 1269787)) (node (lf 6241755205) (lf 120952655151124) (lf 6241755205) (lf 6241755205)) (node (lf 140753663541480) (lf 111055640952852) (lf 140753663541480) (lf 140753663541480)) (lf 3309923)) (node (node (lf 10847144912192706764806) (lf 14362001448) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 64327403610133) (lf 1044940128856637490) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283625) (lf 9002956955159259398182) (lf 141303956283625) (lf 141303956283625)) (lf 1134996725959720976)) (node (node (lf 134152768102578) (lf 12885688384) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555767837) (lf 1044946177043005514) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 8560262128882793775160) (lf 2023663) (lf 2023663)) (lf 981884785264377910))))))
set_option maxRecDepth 524288 in
private def p21667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39327afc38706e6393a096c61108563d741a186df0dc21d1439e86ed0da23c2409683909e8305847a04f5d820a16941a183c69eb7059c0794f598b5a0962159c03d05653d5e21883be9eab124c25c4f5389ca138c2314f5184fa03641104f4f8de21cb6397872c8f6b109c0ad83ff086d1e0e3c187b90f861ed412f8f409e9b124c25a4f4b9a2e39641b38e509e9334cc72e83711ce93a4e149803701963a4c155435b8a3a0d6a7a3c61d0ba535fe66f8d7f06e235ea7a2cb13184e0dc45ec4f439a1638c41b88e1c86b703141ad4f41884e186421b8ecd05113cfe22a802103150ad601f82b484b709ec12d4f3d827605140794f3b828605440794f399e5e3cde0b1814502553cd6026818a9e6710bc21883569e63126c24b86069e5f058c0794f2d8c3e0a3a795c2a106b53ca624280450952019c385863b8dd618ea793c0d9044d3c960b58493030d3c8e13c8169051d3c8604881b684bb09ec12e4f1f84f616b412e4f1d88d612a2153c293054d3c6e2fb85ed0b313c6606d83a69d3b0a5c2628e9d1e293c5e09d814501e93c5603781aa9e2711c415646a38dd61a8a788c0b7006a0dcc75c8f0f9d42032a786c6eb0c8d3c2e27e84fb0c0d3a4e35286498d1a19222fec49d1d2506062fe85f9030206fa784c3b5086d3c1e30682869e0b0aa426684a69e070a4c180847105513c06237803102e93bfe23785c109ad3bf6775861b0c0d3bee14e843308620b3277cc57d0b1a181a0d4c06f035119de39a86769def06640c88d5881fb11dc2398e6281f303e409e80fc9deb03141af421384ea084a318c6310d39380e1388e029de700cc154418982d601640dd81889de3085c74942eb80ee0baa471c339065a238a777c68f0cdf1d143374eed8dde193639e864c9dd716a42d384629dd305ac0c44ee780ee0bb2749c16b1d253b962d584170ba93b8e08183c89dc313740bc81b6864310cc05083209da301dc1774ecd8d2a1bce37a86f29d6b09d41168e0382c20a2a6fbc5a5020a094a435c27b0b6a138c30348658a3a03140f846cd888a1b3426b471388da05ca31cc489008e0afa31bc1910c6b05c403286338cb218c639b8638869f11941a78dff08fa376c01c8175069e37fc23e86351bb518ae17c84d6869f18ac6498031069e37b47008465033a05c432d86310e26130431b86328e0f011403346379c023ad470185c11b9518ce27c84d08b3716b430345978b3617bc2cb434f80ee18ac6498eb51c0611942268449069e0a4c14c8ddb1bee38040ce8ecd05de0f341ec8dfd0b7e0c0c27c886b10ca18b630e85d0869f18ac6498eb51c0611943198ddb1c020674766803f02e2198431b86cf09f21134224807705de0f0475a8e0308ca113c32c865b0c5a18c43838713094e12b421f8441090a121c6f38d5d00b200b405984d3060637f41e68df7069e148c2684ecd85e60c1c6fe85bf09f205c421d8ec79da6196a74dc19d02e118ce15186329b4f1a7c27c86310e26134a333c6a70d3518ce75a849f090118ae700862b1d6a127c24086670c6533c622286cd8e1e1cd437b466789820be474d46338c5601dc6f6462b9d6a380c232844f089a11247668ec71bb600f4700802d19e200d46d386671aba121c76886570cba18ac31986f70e463b7c6fe86cd052e130422246679d6a380c766844f089a3b1c6ed803d005a369c67880351c02119422484470312365c0d684c302ea195c32e862b0c66199c39181a91dbe01bc6fe86cd9bda0c1c3664da78a0614146fb80c51b4d3b7e2df83850a551b3636682ee9dbb13042694ec79d8e18d632f86350d4600e41498eb51c061194678838705553b6e26184d29db3058c07b4ecd809a357423281931c023b340b74ed78552135c76ac69f1da71ca43894ed188ca064c0b84ecd809a35740c984651d993b3e2e0852a9d9b19643168707009e379c765c4851d9313e42534eb59c023ad423f8ddb1d8f00e423281749d6b197c31a86a308fe376c01c829308ca0c0415446cd8d9a0e141b98dfd079a37da366c6cd0e463ad429585bf1bf93b162b180e504493a6e700847d1bfe1194223806b052e13e476284d31d360b72762c02700360c4418982c91bcd3b0e00d801300d13b0623a8037070e0ab275fc45d08960ad618682b49d7b146c2db81f29d770dcc05b80cc9d7311dc0ba4eb78ac603941d34eb587820f346fb82990a0602dc1a74ea18cba191638d86448e5715dc2bf86068cff19fc3a2872a89b30be475044d58af6162c303443b89b210ec26a45d989820bf426b432189e60c82158c29b0561175e2eb85ed0bb13a8600380031d413ace06c823901e53ac621983208d5f1bac35746b38e6a1aca757c29b05691a9e31586a68d730a6c35c4ead8e6a199a755c6a90d693aa606d81549b3f130c2608d9e9d4f18cc3664001800e0004752c48505793a8e31687068cf718cc33d46a98c5a1aa2750c4c105b93a7e14d82b29d3b0b74336c6790cd93a6e35987350e1d1ae623f82b48cf318d435c46638e6a198a334c6790e5219a274cc0df01c600b274bc0e101ba00b274ac0d701aa00b21f0c5ab021a0f82749c0590315151621782e306410a2613882888a7f1514225853e9d23042408682ee9d1f284419c88d09d1b290419a88dc9d170ccc1948a1e9d0f00fc7434e8985260df41534e8786120ad2742c161050d) (ReplayFast.packedGroup 6 0xce419688d291bb2374510832f14813e0e7c181708a2f146c28b45cb8b42172a7f0c14507c93f7e06d80f48c67019c31981729f7b182c7de4fdd820216841294fdb8ac208a210ac55101a608527ecc40502493f5e23c82aa9fab3a5c01681e704493c860ad810307de3c8421b4fd381ca0eaa7e8c5490add02fe06180bf02a93f3e200840307d625027e6c40108060fec49d4fcb848203ca7e4c10b04b93f1e27980a10645084e06982129f8b0ce452146898d121a42793c1611e4d3f0e2d28f769447290c46f832f144512f6193833511a512ee25d844709793af62fb8ebd04493f0607283a89f7f036c1d44fbd886e3b5c2e44fbb85420a7c1ef4fb9821604aa109c55104253ede1718fb58bda17c47d9c3e31f63051c7584faf84e61a1c317825301a207541124fad82060f1a7d5cea30d39385671b8d03070e38527d4c03d05613d2e2d58f4a9f4f328c7d2c1911ae13e8e23d85409f430a24092864f0d293e7e7c182aa9f3b036c1d54f8f82023e3a084c107021200b27c7c2631f1d3e6e0858f1e9f3317bc2fb85d48a2f145c3034f9789523e5675186588cf319e43284f938cae05d27c8c10104be04927b6c2651ed93e3e2d082549f1b11fc74f4ea988623aa27c5c7030d213e260868f4a9f0f3a8c3884f85807e0ac27c1c6610d493e060a680f29eff169416883c89efb16dc1f24f7b810201f40164f7981b208927bbc10507913dd609f814d01e93dce2498f71809a3ba2274c4e909fd3dbe2498ee89edb18341444f5d893a0b2a2cfc59f07913d2e17183e29e4f18641444f219dda0492789c0d9048d3c2623d84b89e0f3ad40344f0589c206da779c4931e693b8e24884b89dbf3a9c3504ed78e061bba75cc6fb0dd93ad6024804b02a93a9609c86fc9d3b139c1914e8989ce13fa38dc59f0e353a163058405086d1d2e062851d03e51d262338f048e8f0a4c76b412d8a9204b23a2c27d1e4d18de01886368e8735d47a5473d8c223c2239dc46f1dbd1cde23b8ece8e6b10a47ae472f80de3a72394c2771e4109c61388f068e470a4c789471d85263bca0d4c4c503511c6e2148ee28deb0a5475246eb806a3ae2170c6191d690a2e138828a857f0a5c17042b9852a0ae213ac295057d085613a8214836f09dc0db41b584ee06d216ec29705b9084613a82108dc709c4742428784e20a1a142c27105090a0e138828285530a4c1544699806e3a22152c29305490ab614982ac869b0a641a642bb852a0aea15ec29505790d2614c834886a30a641a8434b85320d2a1e4c42907910f1621483c48d2f1a6434b46758d3219d209cc6f50271193e37a864e8d1b1bd437146418dea1902330c68d0cc118f6346863c8d871bac36140718e3a01c2338c71d0ce11b4e39786d28e071cf439d46e18e7a1b82344c73d0d111bee3a286fa8c5f1d1431746df8e8a1b7a343c7450d0d1c0638d87228dd31c6c37446db8e361b6a345c71b0d151a1638d86848dcf1ca437346bf8e521afa35bc7290d6d1b6639b86d88d7b1cdc35e46558e6a1952314c7350c511b1e39a86c68bd71d242f546ff8e8e17aa37ec74b0bd51bee3a185ea89171c0c24544458dfa111237cc6fb08891bde37c84448cab1bdc22246538e021112328c6ff088904e632a81388c7f194c09c462f8ca204e2038c63f00e1003e317800e8c5318a40074f6788de05d2129c27304a509561398254879710a41e543c788520f1a1c6c42b07190e462158390871f10ac1c7439388560e4a16dc29705b50b7e14b82de85b30a5c16c4437884e10da7b2c1611ec93d6613d8f5885670a6c1594f2d84f23cb279ac16b1e690ad614d82b49e3310c478c4f1584823c8a778c49d1de1380e30c8e028303131478a409d813a0602175c29f05d53bd628e8ef49da30a7c7684ec185263b0275ec16d1d7937de1398df69dcf0a7c7734639852a18e275fc03f1d7d3cfe23e8e9e87c3105c1f041bf84fe06fa192c43306493a1e14f8e8687bb10bc1ee42af85360aba178c29f05e10ba614f82e8863f10cc18f431d88660c72191c4330645088e13e8222844f09f4113422984fa08a21abc2a106ad096613d825884af09ec12b418b82d6062a0c3c16b030d06360b5818c83db05b40f641f182da07c21afc2a106bd0d661508358830b05ac0c242cb853a0b2a1d5c43107550ea621883a8874f10c41d3422184fa0882112c27d044907d60b681f483df05b40f741f382da07ca164c29d05910b1614e82c4858f0a7416342ed853e0bb2177c29f05dd0d76150835c874710c41d143a588620e92147c279051d3cce273854487cb10bc1f243df885e0f7a1f1c42f07c53a4614f8e90859b0a741664ec5847e3d9a75bc2a11e6511862308f3e9b0710c475b486582da21926bfc27d1d89062624e818899af335c66f8d8306fa35ea36ac0370555199639786648d071a0c37a86d48d031cbc34047258a520aac351872499ab02d4749464799aa35fa067c6eb0c8e033a7b5cf0d0e490b3602c849d0599169e0b685ad0b4e07d2155c29305553da622a80211dd13d9e13e855901b208927b2c4270c3210da471c33311c535d66ba836506fe0dec6864f6384be3d826bacd7506e60dbc6874d759a420e1c725435b85420d6a66bcd751aee0e1c66b4d7586fe0dec6694cd59ec633541c38d749ec70dcc1b78cd29ec30ffc7a04e4d86e6)) (q (ReplayFast.packedGroup 6 0x3fd45dc827b04fa05d432b865f0cba196c7568f0d0e023b4c7558bd50a2607d400a80231d8e046408f808f17860bcc1858bb31696130c26b826303013b1e05b80c89d570dcc6cfc5031d9d2fae0e784b693572fac01c81db03263fd4389865f0d460aa418089aa97ff0c0460e4beb83b6064c0b7827f04f2197c32e865b1e1a1c047698bff15562fac27b8c49815a074a5f5cbcf1fea2ee413d827d17d62f542898ae703ea00d401180b7007602b406580c906da04645e1808f06160bcc6cf84d297ff076c0c980430062402a5f5cff51772140c5cd8ae706e61cda5f2cec709a52ad60228ab483b7076c30285f51f2e13fc13f827909b12f2635382bc89b3021c0e940038496000a000c31309b23aac0004bad890a129a5b7c467090a13e42538f8709a52d7675582dc966f004474f4b27816e032a3a3c5bf0e8d07b62e28b2683b707b459581da966702dc13d827d1fea07d42898c22959b00cc155863100c92b0601982a90d4a18f403341db966e076c23684791791076e59b81db03d92ad618982bc95630f341ab4aa5870e3352488c039122205ca550c045033a18ca4eac27b0496269a488c6591d463c720eecf9f02e5076e13d827d04fe076c0ee891113aa00740fa8453030d275613e827f030926ae60e8b0900721c4c1b88f9e92232ccc13e827f16d22dbc0c28039009a2a940ce900d02e109b613d827d17aa24445b441dd97922dfc01c8ff5182e2c0c1b8826c83b707745e48c491fce2b1c5998be5008a00e413e827f13562ffc0c3848303b62d724d5cb330c0a054c13e827f030e11441918ee683bb07744d58fe7155526ae4d58fe7159926ae4d584c313a926ae4d58ab51542142c5584ab59fce2ad2558c03904fa09fc0c281871fce2ac400d845115761a9c177869b079a0aa41828ac0954326ac1498aa10dee1aa4558cb3304fa09fc0c281871fce010400d845115622ad417683110de92a86599827d04fe120c242818d009a2ac24d5c2fb135527567f38aa083bb06745d641db89860a4c13d827d05f601bc154869b0caa18a40ee81db13a92eb6599900f175a404c5f54f839f060aa2809c03902e2404632f86a31e054036019900ca01f00c40b8900d808a402e32f863b00cd2cde0f6827d04fe2cdc2238186a00f00c4389500585f2134a7fdcf95094d3e5e59581ec967f131416e4b37966e07b2334c4690cd12cf62368f970e2519a62828668966f09f413f8eaf0022061225ec4bd143e0cac46d4b3384fa09fc597c49d00b20632595c27d04fe3c92593c47302ea3b1c2ec4b1f8036023a56bc3930d4907b60f68ad6963b11e44d5c0390e7705d432f86a3055109b67cf8174842b121415c41ed8e7607b459f8387163e09b459e89ab08920e1459982151ffe2cdc32d8ed306e62cac23b84f909a60bcc17c8b27162f0f34768426d8e7607b459f8387163e0e1480241ed9ff600d40f68b33042a197c78680c9023e2c720f6cffb006a09b40f682150cae197c33b8f0d0192402c59781f7163a2c5c12f826503c610f4803500b88fe2c7c59e82150cbe1a8c01a8f02a0130e547fbc04f05952cbe39d81ed162a2c7c1b88b2b1fea07e216fc06f098a0b7a39dcffb006a3c3c10ac035042a05d2136c26d163919a62b3837f0a5109b61368669162d09b67fa8b2b0e762cfc1368b3708da2b5c01a81750cbe3c347fd8b2f019a0dc41b68b1f162a2cca597c73b167e09b459b846d15ae00d40ba865f023e2ccc7fb8371163e2c5623f82b48e7709b459b846d03da2b5c01a81750cba1c0428f8b1504023fd459583730e6e2cf2136c21515ae00d40ba865d0d161cec59f847b165e401c1368b1ca00f00d40ba865b1da62c7408f8b33056a2cf458f89ab1ffb0c0426b4ff79e1a3ff2597c5bb165e3fda802c2b516652cbe56b873b167e2cbc58f847b200700fc74f4b2f88f60df41b88b2f16561614288853ca003114c25c4ff795ae00d40ba865f1e1a3fec065473b95ae00d40ba865d0e022c547fb8b330e762cf27fbcad7006a05d432f86a31fee3b047ff8b1e962b141458a8b169fff11f415a4ffd9ff23fee05b80b516563fd458b4ff795ae00d40ba865f1e1a0bcc7fb8b17016a3fe41c38fef163d3fe601a80ca9fef2b5c7fa8f1116553fd613d827d1fe7031428e81f49fe300f47574fef88fa0aba58ac27b04fa140428181f5018a2caa4d5c4c3162919a613d8279162a092c4f440059da61342001c003000a06ac33481e29223144c0f7490784be26aa482c907120a09844884feb8ace270a750c0cb1d421c4a7f4c0cb1d4205ca78ec4851e393ca61ca8b1b89220b2a1a6c50b01760d320f6c27b04fa07b458b81ef10ca144c5958ad71e222cfa393c7010cb907b60f68b1d04fa09ec4d0824b162908562398b3c83db3fac58d8215165e1c9c56b8f2903da11b423b8fe89e530df41bf8b1f167e2a7623f82b283db2b5c0f68035129b032c322865d02e907b613d827d016602d40f68b168e4f08540a7814101e91a0e2948727072719840ba4215963608ac7f58565075a163c07883bd15ae2cdc54e803508da0674794894d0aa2034c10a868307253fb623e82b296372c6c13c8949045a26b27f5c27d04f2270c1238b1b045e08c44a34fe9966e161c59f4fe784fa09fc7f2c04d03093f8e4d68261134d237646e88d391a6287c19888da91a7) (q (ReplayFast.packedGroup 6 0x174a08dc5631fa5044e089825680e302ec0f1807102e9033e01a824b016a06ac3358ead0cf6195c0f1843d02e9033623c803902e901c633b865680db05647d0406380c601b45cd803908f205d432f86a317521c8c5a48ae5070e2eac1b88b9f0a220df45d08ba9007211e45b381750cb23a8c32d8ed30cbe1a8c14981db09863ff42dd807103f2162429e847b174a064c243874880e30e1c5d58371173e14441be8ba1007211e40ba865d0d0a076c2a1853f08f615942c48ba5170e064c066406d80c601c403640cd840e08d2036cae7006a2da454a8bcf08e605d432b865f0cba196c75686771e1a3b4c5a5868b016a076c12584c300da077c0d381790c7d01b605a81db04de092c26181a70356078c134826b03be13440d881af00da141c2848617023a082c7524071807211e406781f9040205d432f865b0d463b4c0388adf168a046c1b8838306fa2dd45bd8b790a2216240668acd0a790336224894d170203345b9411b855a0c045c04071807211e40ba865b1da6197434586570cee3ab4330807102362b6c125817b034e06942218267801a078a0bdc24b05262c24261817b035600340ef417b83b605f4106820b035e06c41258a9104de130c0d5865300da14240bd84d104d209ac30b81591d4905ee0ed8179049605ec133860d03b605f4106820b035e06c4125818115de2a4413d826f098617142de81ab0ca62bf437e806d0a161a3409c8af3079605741e68915010623120bdc27b04f22a6208dc03908f205d432d8ed30cba1a2c32f8f0d0cae19dc75681db04f602d41b8838306fa046c12581df0302078c2218501034e06ac0bc81af00da05ec16989690c7f09ec13c8a9901910b4e2dd8ffc82f70b4c0bd8589185d05ee0bd853c85a7112461f8c05129a30720bdc22b0b7609ac08e8a970e4d046e01c847902ea196c769865f0d460df41c1837108f22d4c5ac8b550a22162408d853d0b762d847fe84bf098225345a8411b88f200e4224894d16c22d44066c2fb055101c623c80391342264c0ba80b50526076c137827d04fe09e432b865f1e1a1a8c06682ad023a046c4af825f13b6265c10581d902fa05ec32a862905a6024c0388a930c7d257e0ed827b04fa09fc4af499383b609ec13e827f132526860ed827b04fa09fc56d89938496257e4eb899302f2257a067c27b1342033c56f89a904962b6a067c479007209ec13c89a91362097c0ba80cf0cbd268613e827913422b7c1c3837d17062de455d8b650b12091a55dcadf070e2e0c1be8b7908f200e40ed818f02e6196c32c8ed31d462d1455d8acd8b762e042618ffc9577076c29f85650b0a2dfc5c089d5890e13e425249a188f200e40ed827b04fa09e44ea8adb016a0dc41c3838306fa2aec103818f1342268c0b9825f158f197c78680c8957711e401c8ac716c205d432d8ed309820bec55d4ac796c62d4c5a38b5916aa2d44288894d0b1211242a04abb89ae16ec5b18b4716aa26ae2c4853e92cf1a5c399494d86162c5a393c1db04de082c0bc81390d2a09ec13c895912ce1c96309828a8e470c04391426d8892116429e406380c611e42398bce80c726ac136806300723fd43928727182e2ecc7fa8c1706e202dc01c81db189e2b1c5688b948e4f00e47fa87270aca2aec5818acd15f22532581cff5070e1bac32e87010a52140c5ff4abb95763b0435286610dd52aee01c8ff504fe09e457c82ad0d4a1a7c3308ed315762b1c0e98c5509ee3b6c5b14abb80722aec0b94af986fa0dc4607858518451c9e01c8ff503b61c9c1b88387184611ec2898ac70a7a2e3c2dd818f02e6307432d8ed317fe135c2618b5295c70054011808e957700e40ed827f04f2063c0e98b9709ee2d1c18084c3154f0ab476a84d28e4f00e43938acd12991c9e7fa827b04fa1c9c280850303ea0054059801d0072076c065864500d2197455d819102e51c9e01c8ff51e222e7c60e87370e4e3d9a54cc26512b11c9613d827d16062a9c571872503ea005400e803903b62be40788a99008606443194af9829e050403480f48e4b3fd45798aa715c62b1c587850306de2aac2b280390e492aae2259000954f3fd4579803903b6063c57281730cba1c045538b0f06de140c39b8b08954f076c0c78ff515e6144c01c817316122b6c261830108f6196c769865f0d460ab426b83630b762f0c57c406380c602940ed80ad153218de021863680c7076c553818f014a09b401c8ff502e6197c786863b00c62aac5938371015a2aea593cacd03b600e4568c18f1fd12b360598b3295573fd41c380ad164e2aea553c26d13562aac05280391fea2ee45c48aa7159a0e1c0ee4acd958e02947fa81db18462b345684aa783b62e3c5538acd86e22b325c4cbb900723fd45c48b8f06e207725e1c5850a792e267fa8ac7007203c45e18c35181e2e240b94bc386fa25f25dccff515e62b8c5638b0f06de02940ed80ad15322b360218acc9557076c0c88aab015a2a625d9cb890dd52b1e13d827d17652aae0ed8191155602b45634bb38a2607dc0f74ac784fa09e45538ad1158e161c0fb82469557076c0c880391fea05d40568b89157509b67fa81db17722b9c01a8bb304da2e240b9819115552e261b980b71e1d09b605281d5006a076c1368bd503ee2e240c781730cbe18ec0318aab815a2aaa031c04300c52ece5e78b9b006a) (ReplayFast.packedGroup 6 0x3bd41ac8eb716da02cc01184530a0211641788bb705ae2abc79a820503c219ec22284c5169d18ee23682cd058e0a541568431085e10cc1c38f4516860a8477a83591d6e2e140598023003a114c280845905e2303431d81e1040a062a16bc46d052a011474d86570d4e18a432a82d7046918ee33d844509823162166c2cd08963adc23f8a7d0d5d0b3615982c7056a18ec166836d157a11b40ce8031008a019c31e870d1d963082166cac508da0674166863d0e1a3b2c62146af8d5e311c1b98c148d5f0e141b68c268c7710c4217843312be0d6475b802308b20bc4357838515aa18ec60646af958a2ff431dc19d0626401c11a86af0cbd0b36562802f0e0d0b1e24f8651086210cc31d89a114d20dcc1b8836d126a2b1c1668b2308fe2cdc1634ac797622c545f149a1886210bc4af83591d6e24d400e8453070a0e1c77d8be31d7e2ec231dc63b158e2a7c018819d1d4118ee05b80b5134229a428e863a950700c45414ad9842e091a563c8c5164a2ace02688d695332b1c0ba49a1886210bc05980b706be29a2065c0b706ce032a294c3730a51235e01d867d815a01a231dc43108662b92156c485090e127c156863b134203c454f8651090a121c54c893509062acc59282ad08721104218842f005e3a6c32b865f0cee3c3433e8ad914d2235c1ac4ad9816e0dcc0654a99890a121c31d89a115320ab246bc01d031519f6102821716e202d40f0463b890a121c31d8935075a2b64156848302a2050c07a823915b518ee24284870c76257c534463b91ae19f42438485153e235c21c849f006206740b9865f1e1a18ec033800b15dd19f61568485090e1104241849f118a2c9479a804d03be08145b880bb03c219f47868aef9ff21942573c6030be613fa4d4ced3099d235e242848715ce24d44af88d714d20d8c4d44ae7893e0dfc32848d7890a121c4af8a6906c22c5446b4ae596e20b3458c42ad82a2050c15680f694d310c42198b2d059a2f72350c49f0ca10ab679d8ae5143612144628bdd14d22b9c01a80b70872127c06586450d420ab415589a8855b17cc3008a9d05592b9e242848706e20dcc4d48a9d12692b960a88601044a121424384831e762b6e4628f3516492ace218843305892a7e218843315660b3454f4ad98a3e121424385f30c02127c2c88feb13412b2e01880430c651d1e0c9819d153d1be617a8bfc8ca32c340d2846d085e10cc56d8acb1626194457882eb15be0bcc1858aeb160200e43a34651959606942368adb14d22c4c56c82970df23b4c37b8ea305f213e425184cf0ca216fc5758a7d16012b2e56d8aca95c310bc219807705e12b6e2618adc95972b2c0d286030be610bc56d8aeb162a2c0456f8af1078613fc27c8a3a95bf10bc219830905d52b6e236842f086600e456d8af105d60bcc6d382a895b711b401c82fb05521a7c76982688ca31be43288ed30d46133c29182a495b310c421785030a0a2bdc48a8ae095a30c4c5104acd98120f0c6104acb92be2bda55dc3f9080a29ea55acffb02e12a9e1898346950711b474d4a7f82c218641458ecd1ec929a62188433090e121456c82cd15d9299649483ef148526a62188433090e121459182cd17612686218843316620b345ef4935886210cc5a182cd17e1235e2188433090e121459a82cd17c514ae18582ea868f011c24482bc868b140c2958eba85ab10bc2198313078624d20d2cc4d13422f342388431085e26a453282d5034a306c1ac8b0701663a4a0d2cc4d13422f3423881a518060bec46b8347068a29a45658a7f0d360a9253fcc4d13422f3423881a518060bec26082970d660b741898be9009e3bec241865494d331344d08bcd08e2069460182fb09820a5c218843300661c7434d86b305ba0c4c5f482cd1676010c31442d593520694601843305aa28624d4c9a113522f324d0c9a114d229f62fd85f3085e0c342e9841a94cb10cc2178a6514f6180c2f984ff14f929a65348c1b1342314c62681a5180617ec2f9842f187a17441b583c30b7e29fa534cb07034a300c218842f06b23adc00e845308963bec5f483131342314c62685fb0be610cc15a8c3d0ba20e142df8a689343268423f8a83185a0acc79d8a998b123d5a541c8d702a2050c1d6838b17d203d4462c4310866231253ec32d14f90ab62c98f56834b10c421781a5183610cc15682f100460d62156c1a51836116475b41a5885e10cc1758c4d05e60c2c1848c3d179a11c41b48b07016e00dc15681a50d4924ee217893b14fe0fbc5414a93847a0a3a548c51303e528d63968572943710c421789148a573dac29549db8862289a4d4c9a9160d275e1dc89978db21a7246bc997086610c446b8a33065e286a4cbc1cf132d26a61c3837118a626864af8c1a932f265c2188a34932f26842188433132d26862188a32932f0cb450d49939f1617224afc5111d6d24561508ef4918b013c163474987da24da39ec5b7022e0972393c471154d1c8e02c8f5c8dfb109c1fe85230e7a3d3c2b7468b8c4216622cdc61d0b351a167d584a68cd7124c0ef465389220b2231fc715087516f62ff84fe8a13159c1db45078b560f721e5c4671d960b4e7ca8170852703bc074815484df106c086842284d704341f24269898213e48024235890a011415e41e3890a2ad20efc2170315069632480ca82f7036c1d2411d8a76)))) (q (q (ReplayFast.packedGroup 6 0x3ba25d0c19318e52e7e5cf838706e237ea5cfcde306e637625cdcb9b18c2319c1b78c7097372e6c1c38371197d2e6e659837319512e5e5cb8ca1032631d25cbc191033a35ba31ac1910c69259629b84b891ff259412f88fe972b0ec45194b91992606446ae4b8f9f3a0efa5c4c25f16e12dbe5b78a10970f25ac4be898311f23d8c4ad4b8192e623f412f896296ff13ac7688b5894430c9c5104b5192d625f44c18f6111f118d602184730c6903ee74a80fa8a3b14745a84b7b806a31825bcc47302e52dde12f881896eb28044fb833313fd2dce1f78a5296e3040403649678c26259c1454b6f9d1629025b4cd2306de34425b3c31310812c2623c8b0893eb0cb4505491793ea0984132891693eb27d412f894296cb148c1da83fd1f7927e619789f892cf259c2b84a738076023a37fc3f10dfd14ce1958a72823b17e4299811d1ea52d46062835c91a312f446848bd83ca2d4412d48a3917a0994451405b8586016a5b1c017004a023a58fc011163d2cde2fc85ff166d282601c80351a1d27ae48e89eb04c62822489c26112252d862668e8096b3026418f42878c260a1a31ac0310c692d564e289bf07da26f25a9c3ef07fe28a25a2c47b168914ce2998f4685db131c176407580ea01cc0aa42c980a60b225a8c14504492b962138ae50cf52cc62028b31159d2d2e24684b683d308e40f4427182b2099413889670add13d6229845909e91bfe2168aa90b4a1bfa5a4c16b02da088a5a3cf4f0ae11bfe37086fe968b123425944a989de12a22b7c6090a4615ba570c2a1053a0e8a2edc22f15c107a60f48f788aeb169408283c68ae315d42ed8570967709842d085230b9122960ad88a4964b0ea459283a2966f0f940a283aa966b148c4a54b3383ca35fa1c8c0e50451034e069839096633bb421b4b29809e0c7a593c60b07fa10da592c0df06b92c8e0a28228963317142e08e08868b113c2268344962f045c087835c961b03941134b0980723e0a002c0050cb52c1e0ac826504e12c0e370869095fb163c25d411d8bf217c408e4af980aa062a57bc30d05612bce3a582288097012c1d54aef88261742478c0591dd123be47788f1064e23a2143c28715cf259c2b946e39eca3b343714ae58b4a3ae2570c54b0ae528d6378854b1469194e027865295b70c2c77346858d0a0aa20efc44b088e085c0ef801d03e901c628580708d4305743504ad588ce3b2237ec6090df92b3e0ad8fd8825b0ecc096467b82b619ea16bc3ef05ad2b3601a81728dab11ac36a459b84f6166a563c4671d9509a62338268957b05a47e54aa9820a3dfa550c2771dc129be23c8a6e951b098c7ee4a7d82b23db253cc4131e95105620a8f888dc718643714a7581323a72538c61f1e290f8621783e094df00e4154481d94de29c440e825f0f5529c613082650f1129be404883904c61e2a0f8c37303e129b61e682ee94d3158c7e049db88f616147aa49a1891a123c30349118a2607dc2a0470788fa3fc237ec3b50df91b9e51c88d9065e2872365c05302a91a861418eef0e5119ee1f78436860b1b9c36542fd85fa0c1417d8e2285fb385c17e8e108a03109c2158a88895313ac231435f8a2614f21a6c165051d0d1674a80f282970d9c1bf837d02962f6216bc10305ab056c09242c782b23e420f8c035068902ce28281e080cb02cc4af8065058e2c540f8423588fe0aba0f8cadf0c0617cc2188433093e13fc0f88c1517fa310c27c8313071629b20f8c6030be6127c27f843303e22b3411a850117e908d6218838b06c212a20f8c1f10c0617cc24f84ff085e308427c8435151907c6218842f07160d8453a406581662c5456f895f00ca0b1c2178433093e2fe46158c1307862b9c61984f9062629c2059c49f0166194208fc38b069902ce08f846b0cf60b3401b82ab0d4a198411a8a1b0a260b5405980b70e26066c5c8821703ee07c216ac2cd122108d608f82cd08d63a4c0598235016e02d45bb4235886210bc288835e823f047c0a5c95f1779047e35082c700ca2f041c582cd13b50196383806517a61c1c032811f058e10bc21983cb00022edc57082eb097e0bcc5b74065858e052c022847f023e257c2178433093e2b9c16a8031056a2b7c6218c09159a0c4c11a8a6f14e21ac419c863d00c90b560a5811f08ce0b1c765870d0cc200c40b8414b88fe2a744af82c7085e10cc24f8abd056a2b7c5738acf158a2ae427c8313078629c208fc6a103361c1c4af82c70286052c0ce89a105ae2abc5548adf162a2ae4562812b023e0b52383c46b0d420b3401b82ab0d4a1984383819b02e51c1e38386a1006e11ac16682ab0d4a19844af8e9b13432e440788abc926b18447904707893e194401b846b059a0aac35286490ca202dc7fc467b893e1944166867b0e0e2c8c488c46b1d251c1e16682c708662b7c59486af8626286233dc431085e02dc05a8b2d122a2c6231dcb1514f9140621a84f9062629ca254c4f914f10b5e54e80f117190b3616b803508da0b3416384a90a022a84557450192be00d4236837115422af2254c2d712be11b4163843109520df41b88c1301e22e440cd8501122112a616b895f006a11b41668431177a0d9c5e080f1171a066c0b984a90a0315941df44a98cb23a8c23682ad09510b5e01a846d059a0b1c14a82ad086210bc219863b16462f641b98bbd0542) (q (ReplayFast.packedGroup 6 0x2e9c2e08a60882310a421385bf08221ba438a84d709862d7a15fc11906060be461d8c01129a30645828ba7057717040f8406b881e00fc23e8c4b088e00bc2168429057601ac03b8c0109820be415f86b30e1e3bfc5d342bb989610b4215808f014a070c0568ac91e0218d432b8b390d4e3ba447880410575103e224802f08de298c2078bd105f22ed44a68bbb07761bac367440f94c611bc0178bd116821c7c387840f176a130477f8b9c96f30dcc574440f889225342078bba9683112435986c70d822ed44a68b1187762eea569cbd106063afa531c46f005e2f145e883030b7e11945a684c309ae1c64375c6610dd62ba2528c30317a127ae17f8c408d3b1a6c34e86a70d7a08544f58c41183e2fb417f838118620e541ab842d0856265c18782e314c527ae2168427060213e419d4997885629421dbc42b084e0dec2b382a5132e0eda20bc429084e105c52d496d80723c0a39dc3870db511be237802e8db710a451446998d3629ba19ec429084e0cf2237c46f060200e453786a50c7b19847b3446f88ca00e4241846f14de1a9433086eb16150aee15d8be688df0bfc237448386de120a237c2f508dd120e1558edf069111be2248c41180e253460f4349885210ac2818348815700ec768831700ee0f540aa80ab011d103e574846f17390eee281842908560d4405b8ae8860b10a4215850306d60eec1828348877710a421385bf06d6103a1dccb6b1de22c821a5c07700590cf62df840e805f00bc19e8eab17ad0cf601782db85e63e12017c33d173200bc628819b05b500be1a58bd7005e3fb456942db962210b42138c5709f2119c19d86c50cc22b32017c33d17320d2c5eb8b11085a109c1dd8c51005e0cec27b84830d6211f41dc402f867a2e640cc86c50c7a1aec35983bb18a22c44017834b17ae10b4214806700120b6c7f783091815120e330802f03322de462b407380e601dc75843bb885a109c34c834b0db62f5a19ec34b17ae0cf456983bb18a2120c36dc6bb0d66315c3608c0b061206744bc46c1885a10a426082d889070eec39d8c50877710b421384830d5a1aac36d86bf07760cec27b84ba89070d2c5eb847d085a10ac21383b909ee0cec36086db07763d5425c8b41092218e45f743bb8856109c2b2858f077630da1dcc483096e12445f7433d867a1b0436d834b17ae2c44215842701e230dc1dc83791f520c346224215885a10ac10a433d86962f5c01e842d0856109c19d833d09ee029439d8c5108fa03c425b896d13d6039c73a8c7b14d51cee213842d0d33309419d434b962200dc34c8c370696119439d4ebb8d4a198406649d783362b3234ccb110856109c1be89d70d31309627c8c5686972c441a58c25085a10ac2138ebb0d361a7435386bd067613dc62b84f918a2120c5f78ec1872a28ca241c42d08560ae424184b69d7f109c5084ebb962200dc7818c56869700dc1b882a71dbe10a421580b706953ae6359870f04d13ade213842d143d369e21684271b4d3aae1808c56959706445654ea18a16078274dc4190bad3a2e1e8835d06b2156c7df4d238cc22a0a505c3bd1a45234646884bd14220cbc5054e77896212bc2314e758abe0ea272dc451089212e2711c51703dd1fc64e28dfb13751a0e23b86828fcf1fc43f38dfb8a46270a28ac5190a2a181a6d3ca6f1b4e0cea6ebc4930315369e35f869e8a1f143c28686069b0b025c7824d6b89c205e439445538aaa154c2314d65847e1d126aec02505dd348e2ab83a899df09940364cc9807e3cfa65fc4990c0d32ee0b581be9953005c00f8068992f270445a833113710a260ae828898ff0364079496782ba259a63ece5b06da393a60ecc1d1cc131ee0348049009e0c8a029c2cb00a63ac263cc04f00d12b9e573828a98e709041a64af38bf217b427f40e581ca29a46c188f115e5319e2d588d898ab12c42578eea98a70364114406580ca06924f5c491096d23d613088f492b323dc4bb826312b1245e48b89ea92370ffc1f4891a989f29144ff8265124907c623b81f088df11bc755412d87d204b20f4c55d03d12c362b18b0c91e312744784b958bf217c424689650ba5012e027804a92bb25745ca8a43075e28da607c74513c9259629d896493cb303c4f28231046627624f2c9e5045a280a626c18f1aed10de3088436987f3b541524c3d85f2375a61ac1931ac92e564ae83b5172925b6246847d096d25765158a2f0766289a332c6650d2523ee47d895d04be25b2619cd71032638f2617c98513060ccc4bc4c2d8e8635d41be83631a4d308e71a81931ad529ee0268ba487ef0fdc2018a7a983b39dc1b88d34983738fc0c98d72982f359c0c98e1892c3040c0808960979f2f3c0ce81911b09125e24b8186981f25ac4c3822f12a523fe47f8974980b30140cc818f18fd301664c81911ac5300e660819318f12ffe5ff8d89032233225ffc19d032631fa4aac97312aa08bc4c74be982c2056c47b49f593ea284a59fc06f167d2f661b383791ce90d961bf837706ca348a5eac37f18c12f3e63d819319892f360cc81911ac92f0e0c8864697733a547ad4bb3819a11e401c8f9e8f7333ac67c836f19dd1e0e3c187c302c21ee231ac6370c6a11dc2368e8297432ecc5d0819b031e31f25d0cba1192d2ece0cc819d032235825d5c2f5060232ea5d4c46d08e611e472f4ba5892e) (ReplayFast.packedGroup 6 0xa7c2128a95177e156c0b5816d169a2c845b584c308e60a645dd839f07b2181a14cc425152a143c214842b05320d8428580bb178a0d441e98ea70c0e11142ab84870a8214f44b28bca867b00bc213847f08f613fc1b1833d179613e4520433d805e11fc19e836397a230c41b18375183e0f3462044eb805e109c273850909d611fc23d86b505c60f345208a110d7e27ac5e846bf860213e45e544eb805e142428885ff15c213ac27786bf08c51ad6017847f08f61ab43618699176a2f2c27c86b48d331a643608c0109f2369a34cc6b30d311b0e017847f17a230c41be8b0a8d5b00bc23f869d180e0bd45e845098bfe1ab428446bf884e21222adc4110c0e3ac42ad82e708c51a7617c8301176910b6229845705821afa1a9c24503a501ae088802c805f10b42138a1f067e00bc03584270d3a0a841db8353109212a435f82c10822118c17384ca8d7f12a418e832305ce053473a84628d77139c5a5469d8856109c519833f005e142434e85ff0d5b17e418a8fe1074d1a7606d802f0a120b0414e833f00d6109c1d385f70ab619a475882e71092118a334c147062e0f9231fc4b909fd14261d283a3029a17fc19144839aba118a21fc4e718aa181a017c429084e00bc51c42a5863a0c7c2ff80ab829a0eaa017ceb7054a00bc05582a100d6109c1db88490a1102ae21584271d820c72017c02f1d6e0a940358427076e10fc14e80ab1d62120c0a3889d0a0316ac1f240ab9d6e0a940178635015601ac21384e7148a104c1578a1116961402017c42b084e28cc01781730a46109c1de8a428c6b0f741ef85f91f61148608b8f7c8a130d4c254450198020bd45e54483863a3ac41ca82c1028e10441f2443f966e0c72208c5af0b66118a207c4e71d610a9620882a5015600bc213840f187610fc5e582ff0702295221fc06b1d0d103e208806b055e10fc241842708220a940178a55081e0e0457f4483854a10445698bc4887f104421f82ff06063fbc5e8443f882201ac15782a5082f2f141808c40882310b4213833f05c6287a207c387070a2f121ddc42914710ee604c8322876f10ac2138a32869317fc18a83aa854b0a9419fc429084e28e2182c39d062e0552152c02f054a0c141e6817306de307c19ec3011d7d0c161e6842d084e0b8c533838706de2bd2152c3cd005e10b421382a5060e0b8c5dd8b7914cd0a960b983cd00d600bc1578b7917750856247855b08c505ce2138a2a815700bc2148427093e0a9427c83b702e60854182833d06920bcc17c8bb500ee0ee45dd833f077602ac25e82e7147102ae1ce8a95084a109c56d8ed1062e0f540aa812901562ab40ce898287772ed41dd8adb062a10ac2138a77150e140427f85230c3a2a2a1ddc42d0856109c1dd82e714d50eee214842b084e2a121dcc395079a29b422c8356867f0edc27c80a5085a109c1dd86c90d7a0cfa1a4c33d060a08540b9802f054a0edc2078bb507721aec3638b11072a0d221dcc4f9085a109c19d433d860a01ac15a430580d60ee420b83b9067a0a9403582b3060a2b0a19ec2a5060a01ac017833d070a0acc54d433d805e0a9427c85bf067a1ba431f43b9854a0edc5e2802f0c6a0a9210ac2a5076e13e4216842708220ee45e28baf06060854241833a87730a9427c8411005e01ac2168427082e0cec35d86bd0d4e1c4410a83b917c1105e17982ae88230a941db806b08220ad45d74411854a13e435a802f076e11a40358295090a085435686a70d523a9c38284a308220ad4588441188d20ad45da83cd129a1b6c25f85210ded05ce01782a509f211a421684270822159c0b9833b0d7a1b0c388870b094610fc2694173854a104401783b7082e05cc574441785e6105a208c2a5076e01ac5df841106060ad46144411854a0edc5df806b0cd20c1415243b98b7e10ea1dbc4f90602369a1a4c42908560c2c1e68a58854b00bc1dc850917a210442348bd105e60edc618842b084e0a9434d86a70d8e08541a48bed183e0e5453b466985662afa284c06b2005120e35f86aa87730ee420bc06b055d0ee65e8802f08d20ee401c848287730ee460382f5141a10461c38b0a8773307c23483b907ce0bfc1c083b7054a1a744cb845906a63b421dccc1f18820f3439d8b0a82e711a41bf803508221b5c36e86d90d4e1984390821513ae05cc3348baf1716064c1dc440f9d721b020f8c3091f0901ae207802f00d607c420b85091f090c1627c842d084e0c1235ac42d084e0be4360833b0d7a1ad231ac4f9085a109c18185bf06761af4388843a8a1313e4216842705e60c1619d8d230d8907c6017840f00d607c41828567075a11f421385010a12290a280c42d0856109c53585010bb3139c2c8c62109fd142631085570b210c16035802f081e105c27c8427148107c6224841709f200fc1828abf015a142475f830305f230a45fb8077129a2e8c0478c110b8204640f88afa8a1310b421382f306120cec5fb86bb0d661b02182c41709f2111c21684271f0a0bcc186830906761aec35386b3042a1b0455b8bdb17f63fdc182839517e511be2738c7a882f109c5858f85061a31041c28a2a882310ac213850885930c5c164406b881e11f46258465005e01ac179830d061230ec60085bf0d821acc15fc70f0bb101ae207847d18961124232802f00d6046415f8417082230ea20bc427082e))) (q (ReplayFast.packedGroup 6 0x1bde09d828e8dd71bac44d861511411bae3078611112d1ba65ff8bcf0b8a2e5a0b2c1651e591b760e086dc8a0f0a7c15085068dc30cd419588748dbb071436d8829106a0cc43b346db89e60a7414f80a106491b6673983711a611b5e0868fba8da3101c1f888928d8b1e6c364814710fe1b1404187728d8b1b14197886e8d8b0a7414f832509ce220419986c48d9f139c18e46c982c604aa362c08d10b50f0e67f8d0507863402361c26512091b0648389048d7f09845b246898d122c1a1ecc60707b2157a35ac4990ac63fda356c23d1ea11a7613085ca8d330fac20183fb126d1a0e03d82f083bb11e40ee46698a220d722ccc5ff0be2166231ac52f0a6a118a0eec03903b918ae4e883351175188e70a862319f60dec685462386fa0dfc70e40df81be0e9a2f4cd1706ee34422f2c5e51a5a0dec69b45e586fa0e1c73f45df86020be472345c79a260dfc730435f86be07e22dbc46b090e1a12133c24b04ce06aa2c1c0db0aae0ef41d345818462268a21fc61b087d0e462b183908adf05a463f43d389920f4c177455f8a2a0d72259c453089612ca2adc3cd06b9143671d83871c2d14262ac8d648587139c16183228633188c18c44ef8a2e07d2275c6810421129e0dc8ee8888b1304315442d8c1a040c1fc806c88530f3c1ab4425973e1ee220acb3512a10f5628e811a817702ec75043cb882e07ea1ddc1e704410ede23e8ee28743121c25343518b0a3c221a5c4c309ad0d164968a57080a2952000c351034a0d2c5e3800117c623145628a830cb63b4c56f8bfd04d2310a000c351068a06941a58bc715be2ff4621800107950e7e218843302290e7624984b686a30d2c6648bc6868b0d1401a8b0086970d441a58ac506c711e41b0cebb0e390d46217843306a10d2e23c8039085e10cc1a5834502e2197c35182a906a30bcc17586f8869702b42198479007210bc1a58bfd05d62d6c1798c4305521a7c76988d31db50d2e219865317c60bd41898a6f0d361acc59f8b5a868b06940cd819d03262e4c5628065188e0d1458082cd0d06159c0788c2a868b14142818b7d1436305219fc33f19d20dbc673433f870e0dc46de4315861200fc047430587ea3eb2138c6e10da105ce13f84f10c0d045624882c480d70454035413780760d2a098c2430a85048e06d811182c603d2017ceb7026e177c21381110bda0cfc13881230c3a18944ff802f1f6a1ab41f38a11082a2494627806c805f00bc138817302220edc23f833f0bde0b8c75f8361079a3c62091c17304e200bc23d847f067e109c520812305c6284435f83631455048e0b982710222109c520802f08fe0cfc2f6851f0bca04dc09885df1f6a1ab41f385cf142228ac18a8a45082a30c42e38bd1124a1d041be864f024509c60b981110bde0edc570833f060a17c4213842d068a09c4424846305ce3ac404c835084e304441828271005d0d1608883b7067e0c142f885ed005e3edc17185cf063a3ac41ce853d074204fc2c1817301ed09c6310861d0a7905ce19f8305022217c42f6802f0bd210ac21383ad0b0205cc7db82e3082a173c29f831d1d620e7429e813f029a026c1ca844714ee24f45448a8b1e56402400a8345157a08ac1388a0682e7109c508802f0222160419f8305084a0e7c2e7826f0a7a1ab41e683bf0be217bc0b980aa873f0d84088833f1f6a00bc23f8e86860b109c1dd839f022217b42f8802f0a220e741718305046a0d821cfc1110bda17c40178511073a0b8c75f43058856109c1828a32873b0c743348eb0860b044401785110be217b42f78425015619a475883d505c63c640b9c5cf0bea05cc21140ab81560c8a0b9c16306090446088817286931cb42b7431b8b6e096a18cc2451e4504461db8111067d0a6623d84fe82230a64088831906360d2418e82e7053e157c0a98425005e143c04c802f084e2124231847b09fe0d4650888db066e29021a4c5f7073e19a218dc153029a1094303831b053a0b0418b8427109210443568a1086370eac1ec831c863304440a98425005e0a64287814d028e0bcc1718a79063a0a741608319077a155c30383a70b660f3c1a8830e863300bc29e847b09fe00bc23d847f084e290c520831517a2312c2508b08862b00bc23d847f09f21a645e54299822205342ff831b07520ef42ff8111029a0c6c1d58355005e0a8404f809b028e0a6453c8417011600b214cc5ff0222053418d83ab005e144415083190132109c50884e7084e1ab42548895066e1dea088c349067e109c08884291d61044614c833f06921114161839d072a00bc21384eb1422139c5a285f9062a0f9408881150276148431a826b09e60a7421384130a7e105c016803b075a3acc55e8b2f122e2e5c5a844eb877a0a62222c427063e10a61718a1086930bcc19f802f046a036c214831f06460d241e68360885300bc1798235067e0a641ca839b088a0c5434e8428888b11147584417889e117c29e436186c2105a222c42506c2111430383d3082d111654a8301152d10a660f8bd106e22c2a1b0c2ff14a10d4623f8e9f002e118a19ec47b0a790abe27782c106450a6619f84eb1d620b8c19e82af06c613ac75882e3067a0d44017830105310d4619182c11d620b9c171829f005e109421383511076118c2ad850d029e0e9a1a8c29f0a22218423142999d620b8c19182af0582) (q (ReplayFast.packedGroup 6 0x20c26d429190320c9c409428786e2347a139c89305a221e20c6c5ad1e8d009e427802b031a0a7414f802716b20ca4420402785e6009c00c808f1f36206419c8762831b0214428845d089a0a6c14f853d031a148c2668e6d05ea398a0c6c18d05e600ac14e829f0542207c2908421065221e418e85f91f910636042885108ba1134135853d04e6063442a427385e60a1c203840d0f5909ae7cc817b053a0a845c78290831b148c5b04085831a1c8443781cf01090636440829d053e0ca4139408586561dca015c18d058e1e6c13582f310a20f84304845d089a021429e817b10fe100415287e700560c0417d88230d8a106c1ee85ed18e500ae042845d089a14f416383e110a21824135818d054a1f9c43f840105e60a6c14f802b0b820d2617c8e10805721fc3cd824902f61174015829b05f6208c362841b07ba17b41a68e1b1b4608dc12581f51b690bee34e8ed71ec90a9614d82a51cc60a6c26688810fd23872152c29f05ea0a9426688810fd238a2152c29f1cd9063642883e104d6101c17d82a50dba0924015845d03ea1134042853d04020632152c5010df218240bd85011676200c39f822f0691063604282fb08ba113429e802108aa063414d82a105490bee16382fb0a0e1b5c3c7450785f60a74150811b04d60f8420388510a460bcc304808502f600ac21183dd0a0e208c2808b3b110e1cfc3968fd104661f0a283c5ed0a0d0bee13583e1080e2144291845d089a021429e829b053e1afc7358e5d05f63a0235fc26b05e6021420d426b84d60b1c42883e10f461e6c2808823039a072c3d383390eb109ae425826b058e1b1442883e108ba1134042853d05360a8429183fd1e91141e06c8c73047a3af2135c29f05420214046841b04d617b442883e110b6218c280882318e61f8a280c5a102c21afa206c3e70dae1b421f0c08510a90b1e04288551086117422680850a7a2144131852305360a847a142a5858e191a143c287081a1024441428790da102c42d408590a205ec042850707ce0a9428083e1039e072c411815904be08cc7a086f9112e128414343e1854a021428383e705420f84124817b03961e0a280c0850a02051c15083e10f721e8c3c9829d053e0c9c18f8796854b021415083e10f720a943d18793066a1d62152c0850f7205ec15286c110c61f8c538893c8d8302142808147053a0a7c18f84db8dc21df41938770858f1f243eb81790f610a9604287b910fe216c19a877284e721bc5ac83370ee502160428273039e22343bc8721065e21ca139c2a5010a09cc36084db02f63d9437686df0d862aa439082c68d87136c428817b053a0a8442d812d10ba046c37587fa89b70fa41f5885a858f21440bd886f025a1dd2152c273010a218c15288510c261c8443a86ff09c207143e842a590c6208c43888d284e70214428827305e60414124829b053e0c3c1f3889b08321b04309884500d909ce428817b04e60a943cd867b07de1bbc32682c70d810a9614d829f054909ce14d829f04e60a9620c830e84e71e3c0bd82731ec61b72139c17b10a204b4390893d04e629c43e4427390a21844139817b054a1ff42708ae514e21b0a152c17b0c2209cc2a58ae509c229c43f24085909e1dbc042888d065a21cc3b383390ef10216042884a81a70d0c069408590a205ec19c82a50ece021426d84dd10de1f3c09683e90dba1dd63fe86eb845e29fa042c6eb06720a94196876704e621440bd886f025a1ff42a58ae5010a1e5a152c851053a0a7c1508773025a1dd419682a50ee11dbe3e987df10c6219c19c876e8fbf214414e829f054221dc42b87df1102225c447812d054a22223efc3330fbd21de1948876927b3d8c41147d38ece215c49e81c3129a136c27087d2929b1bac37f8327111924f6431832d10cd1bfe193827310a21be437f887e90ef0c9c44b485790ea21dc199885687bb0a7c15083e504de0f7249bc3871a35245e3b5832f06722104390884e8cf7184433d46c3853a0a842a4854b0d85241e0f281f890e31c8437046f9853a0a842a4854b0df11ff614e82a10ffa046c43847e9839a1fa2469c1d10ef922ee14e829f065a2d6442048a184ca10b2422cb770f4505160a280f682f7212c0bd83af108505ee1d6817b1089226e3d1841910c51fa613088228fbf0cdc3be417b853a0a840bd46c38fae046c3f442238ab2088a230c06908c11b060e688228a171b0c36042918fbe0a445d980cd0cbe1a8c53782f5053e0a8473383711a390a4614d87bb0522195c2858a0902e9142e14d850a85230a6c148850b88e6395a148c29b053e391444d82a11c960a74721829111423da46bb8c4d0912376c32a85030a1639640fb8db291433ab40d681a91b41226e2608e56908f00c42398be502e11b6e3058b3088c31f7c44d8461108e228422684550972211c12186da914322843dd81911b0122860ce87ba908f1eec4238c0291371eec44d88a1108e066c6604847853e32e414e8cb5089a115442348a18fbe08e4649489b8fbe08e436dc89b0f760a7414f8ded1bce2e447b486db16cd226e0cc87ba908f12dc3908b66906b07147b48508905334bc1b88e70901b17dc2e947b98826141a3b3c29d053e2d62280c29f0542140239dc3ad18591c8614e829f0d9d1b760e186dc8e3f08740c5470b853e0a844068521108d1be6401811b110d) (ReplayFast.packedGroup 6 0x11860b58fa487f31e841fe879887971e043e08401011a1ef2142c16d02d60a14793822b07961f021e4c60d030200a41e485c91092058479386950c8211541fc81cf010e11763d283330f210fe63c0829b02d61d5c5b18091014e0fe418581911ad1115604680830a3e05b4100875d066a1f821fcc01f02d6005c6b6819100d2327a1e4c5a1057f205c3c4826b811a020c40783350ec10606014840d0536046440e8853030204d408088090f66205c53e84050d1e1a44337870304d6178c0db817905431fcc1a687d884d718340b685c90a3e09aa0c0c40d0052046440e885303021a543a08a7d101220c42d0860b080a172428f816d04021f6a0c0c64f081a00a408c881d10a6060456788308303193c0c08acf102d09ae10087d8830301c4202840b10f904c614d81ad09b1033e227816b08ae2d8c05684b7172d01c63068b70805310340b6826b04b2095c22a859d01fe042c03888390f8e201c44887ab045a00a406782a10791033e37286971c062272014c29b00e21f1c22a880702f2103441c822d02da095c08587ab04d6224407f8249019e1fbc150813102da09240c084cd0051060623981811d5a1c3c22242a187de2272067c15902d60a0c69e8d710d2a0604239864f1d5a0afc092407182da095c08580ff08aa103414d82a107f2136c0bc80710f1608b4280816d04b217e412b810b081a1e2c30682cf04d6051c22e80cf05361184145868f0cde3614758879488c305742308756819f05b40b58d511a8a04c4261806f019e3362280c26b0f3e1e841f682e11606167a22ec45d0f3d01c603882a0826309ac0b6816b1aa6351c6c385011afa131403780cf19b901c61328130805309ac124845f02da00a40b58d391a8a35242398b151a7e00e4038835d1a85140600c845f089e116c22b830b090504c620687db02da04c40fc44db8fea09943c343f98f6e09943c042a1881a0a6c26d82a102f20fe226dc16d04ae042c22a826b0fea1ffc21687868543103415083f982da095c085826b0f6e1efc216878085431034135816d04b2167412b810b07f21e2c3c2879f045a117415084cd8a3e080222ec3f30f310fe6135845d08160fe443d445d881a09ac0b6825701fe1174417860d19dd11760b58d6d081a09ac0b682570216117407f812504e61186043842088bb10b40b68257028e09642fc829b0c9619bc36f8d850e36209c1678eb088ab05b40b5825904ae17dc591413d827a0a3a226c75b06721f121d5c31907561d7419c87ec887f05b40b586ac882f05ac0c88d3c881b0c641d587dc880f1fac1f0c31907550f760b48f2c879708b47a88800875705b41208a7107950d3611c832782da05ac7a8431b8f5e08b43ea420d848620da105c24f0416083475242fb8c3a13fa16cc7a104be205a168c7650ec2097c3ab42c79ac6064c70542c1858e222c16087a0858f0b1c3cf83e90f310b1e1f783ff10f50b061fa887c85371f2c0e187cb0536071441f876906622132098c13104010a6e05084f3197509c6138873484d7045c14d4131889e117c098841684b713b40df41538bee17bc37b825a829b291449283f91471031e39186b50e8902661c183711bf1023e00c809f0136054c0a6814708661884273808f0132117c28a8517018e0224016417b9aea1d0c39d8828813305ec1358098854b00f403442a18c1a264c142409989ce188427f801909ce026404f815308663be425782cb063a132473b876910920cd441d426b803205ec27386210132053409f84ff0b1e12bc13582e5058d05ee04c813f077a05ec6548fde82f700640a68a0b0582160c310843302a6139c2ab8607077a026409f84ff09623f7c2088c7b002a0d72047c4e7013204fc0bd83bd011e022c63d8fde811f05ec1de8099013604fc047803b1fbd0a1e00c85b10b6a39da0bdc01909ce188404c8153029a04fc219817b09fe15f42c782a5087d05ee273862109fe0064143817b09ce02640a9814d027e10cc2c78ef9095e09ac17282a10b620b1e73b82a5995203d2150c2e50b72117c28c851b0032027c04d814d028e022c063802c853f0fd420583ff151d0a1e0bd84e7013e026c0a984330bb23be425782cb063a1324177417b80320a1c0bd85b30b5e39dc2ec429d84c626d20bdc17b09ce18840a984330c0e1554135429182b605640ab88cc850f05ec1488286853705b418d4291802e02640a6813f077a282c63c8fde850f115c135427382b2055c3b2426b89ce027c165831c82f7139c3108153086605ec77c84fe82f70b9c17184e70c4202642d7817b09fd074641283350ec9072643483350efd05ee00c8b631ced034e0a680f6810b2734132890c8033212c00c88bb122d00ae5e18b9a8033213c01587bb0032021414e87f70ed629d40e488410f9a025c2708179036e19bc34782e11095021641181d10ed500ae05289171095006642788350031009e2a880d2804319e416c4019804e20f4043817b0042006401583bf08c100ae015884b0ed60ce4427402b853a0a8406d83ab0bfe17bc22684550c7d009e015802707821c2a013c08508ba1134135853d10a20a7c150802704e60a441438e6885230a7c150836f126d09ce14d829f1c92148c42a402784d60214013845d089a14f4390885105360bd417c82730a46398a135c0270e420bcc015829f054209ac1488521083a))))) (q (q (q (ReplayFast.packedGroup 6 0x11400387f30f0e01b43fa8619012618745c483e707de17542d587fe8127201419981310ff101b60e581cd0ebe0ce44024007808a040c00f816d00523d64003878900da024c40481cb039a0f2a049c16d00523d6414d809302f21eca049c16d00523d6414d809710363c9c199812f0d2a203c09a8091012a024c3278120812f05b40148f590536073c3b08091025d01b60b680291eb21e24022801f053605ac2ee84dd09c206c440d8811039a073c40480cf16c61a54179864f0e5e0b5c6b482e31029001e00f80290b760a6c0b6816b034604946a581d900da137426f884d039e35c45b1847305e6135c3668719000e0e4a036c16d02d604946a5801f049e093414d81a3008a040c213827700da025c0db867302fa04e430880d1041207346ab820d0fb505f633986710272083c2f5409782d60a6c00f8097008a00a42dd80251ae211cc0be84d70e1e1c643598661167e03340ba8d691ace00c418a80ad18e905f61798b630396073c199883280db05b40b581251a96076400f824f049a0a6c0d081a3008a109c13b86191e4e04bc34a868f0122025432786fb0a9e35c40be82f316c6073c181833300da1e920bec473008a040c00f80290b761b343a781210ea504be7938eef036d049600f829b034601140818427005216ec13b816d036205f4092812f03021864793868f035e06cc080825105e61d3c37d8daf0a9a11cc36641af9e4e1a3c343829b02fa05e412985a30c3205b401485bb1b5e11cc3c087511712100c366412f853605e40e581cd0899049614d8179035e06c42138277049a082c30c80d1039a1eda081c16102be056c3c581cb0ead034630c86110c2a20cc18c889e808b0294400801f053605b40148f59102e06840d187550b7605ac3e081791a9635c40ec81d708e61fac0228c75015a2d8c3bd8a7105e620c4366822d09be1a82022c473053605e40ce803102ea195c32d86290caa3b4c04a804509be153c2688aa10cea122a052c43f020620c43d080a50ef6073c44a861701a221840b680291eb2205c5c4840910f90296081843f10621e8406880a516c503460b6816b07222214215815900523d6440b81010536021c3bd809101a21a5414482830c2608ac111889881a300a414d827702da05ac3278139024a03441d5410382da00a47ac812f01fe06cc04381030f121d5c082832f0f3e29e43ca410381fe05b40148f590202040c3b08815065e29e440841b382da00a47ac81b3101e04043c841b3866a06cc0808757039e11520d9c16d00523d64206412f887e0a6c1608091025e1d940e782be82df04c414b412f85360b04048843f025e1d5c0e7816e825f0a6c00f82c11e4e1a54327868f0c3206bc0498095012204bc21381210366100c03641b382d6007c14d81af02da352c0d980291eb209dc407824f0df6151c629412182d605b46a580290b760bcc6b88087098611cc090874d09ae02d401a800f9da6003a160c43f02da00a47ac82d50f12202430c8413101e04c4036861d0581104e0b680291eb20cd4206c761039e0ccc40d42d5884e10fc0b6816b072200a414d8277035a103421681d30c3a2d8c16082d5082e056c092862f0c9a034434882291e4e3e642ac882d082620dc417812d1055105e0b6816b07221e2c3ce8f41076614243d442d58c961a3c16a8416858300a41f385d50b560b0222ac3330f4910b60e7844f02d6115c0568b970a1212d220bcf270f1510363db861917d21e042138029053609dc0b6816b1e4e1a5409c80d117120eae11483e71f31007e00f81cd003e00a41d583f994e21faa1d5c01f03960eaa1e5c81b06721d8200fc01f10410afe0988833052f0ccc412401f84e6007c12f878c82df04c422e401f853606b40b787c1082e321400f8c4882df05ac69e829b035a113c22b801f03a604c40b7819317d6366a0b7c7c506661ef200fc0290b7613dc0e78d9d16c611cc179843b0e3219840b7801f002e105c0348c8484e705b40148f591015060614d81790f6d033e79382890ef501c635b8b3e8053033c014840d039e04c2014c0cf011a1e34429840d1042103413980290536033c04682bf103a0bcc0c08a7d085a1a5432080710ec202440538417098a01bc16f866d035501c653e868f0d0e1a54320864f085a10341398297053601c40808a8d1f1e1014090806f05be1dec05a86b70122029c030805f001d0afe206881d0f6e1f1c3d9878100e210143e0428582d60be417a8d71057e386c0c987071c79033e0148285081a2094067876507930cd441840cf881a1edc0e780ce850b0604014840d053606b414281d3010620741e487c70f661ef43c082f700e10f26206829b035a074c067c083103a033a15fc46119450a161428869039e1dfc19a889c850b00a40c081cf079218345b18119057e098414286950d22190438183cb10c2133417c85ca87971684130860d09b211542e443c98eb609ae3de83350f81074670883011c4d07263468f76830300a40c081d103922274130881683930744206881d0792073c04681c904c209aa1e4c40d053606b40e9840d010620720e8c40d104106060c0840d07921e2c418840d011a020c0e843c983020f243d5889d011a020c0e443c98302183414286950d22190438183c907960fe40468083099a136620083fd10b1133614d877b10c202440ae80a70606) (q (ReplayFast.packedGroup 6 0x6942388f030d361a9c35982a1016a257c5ee8bf506262a9c26082dd165a00344ed822302963a4a05ac2a1000200dc0d28f030d3603341448c0d184e02d413841a5819a31644af8c20816b02d4066843304a6047c3298bf106261a9c33b86b3154e06945a182ad03c10696221844103490ab61028ef28513000418082f5054231644af8bf4834b0b7400482bc819b000423a8037070e0aac3528661019a000208fc1a5023e064c0d282cd17660002111cc3912be304a08fc43300cb260c4bd832d065e26140e788b0800301941118001061a01947d4825280cb094c08f8bc1051201940788202852f073c4684289886605464df89b9065a0cbc4e081cf1169050e229844b096d047e08f8065075a17cc21886010b2a257208fc065052e0a22032c1510286047c03283ad01ed019603282ad049e2f02032c2ad04a6047c5c681a500ca06544628bb117a60a845db86030be610cc27f831309f2262a08fc95f055a2ef412980f117822bac05b814b006a3fe4322865d057e0ab412980f117822bac0a5895f177a02dc7fc86430d8e10cc329847b0b0e2ec408f891116d90afe0d2806503261c4a156ca9d04a7094c1508ab90446000431d8bb7055a0c0460442ad8446000431d82a106c62eda150c223000210bc219852a84a7088c000863b0542069423682ad05ea00e41548b090d36067412986b3153e0c4c59f8aa2855b0ab4557819d150619647518ad517a50a8611180010c760e7c1508aaf176200c41898bd305f211cc0ba86570d662cfc5a742a185ea2c7214fc6591d462eb214bc14b1626052c1bd8aea851310c44dd824312b90a1623a8aa485070cbc4b7427788a61502033c0311fae18c403342739a461c32033c03100860644033427194362e12135ca65147909561c5863882a7054c495422384460f9c2fd85f30ba9094e0bb874684a311fc80142238446094c128893a84a710bc14f825307d20fcc4a14253885e0a7c4a083fd127d0946111842f04a21d2449c4251885e2aea127c5851ead088e04685fb0be60f9c2ea8222849b29341988a5e8447088c217824d14b629841f98a54849b09341fe83e914b908de11b893307da24ba126ca5707da294a11bc3ef080a2972112c22507fe2dca112c92f07d224b2111c22306060bdc6044223885e10cc1754215876a1ed2108c227045208e40f941539226246209ec23702a622f411285ed0279083e29c85310171083639e81f4841718345c442098b562bba0ecc0d101e9075e23d854280af015c36541d185de13242ea41c9813e00b20dbc15f16c906d62a584ea819f022403f80ce836716ac2e941b18bfe17c42c941af895a10e425541a3892a32fa013c271004d006600c8634826f006409b41a1803210420c0c019042901ae00c806a82130064084417d803231520b7c0190aa503ee00c80fa827300645dc411d8032047209ac019095104c600c8fd4825f00647bd412580323d4a090c0191df9041600c8eea8207006474b40d180323a52067c0191d3100b600c802c8173006423140a78072404406640a5832633d204bc15b0db50256140850a81271464214406d813e0b0a030c23d0add017e23689d6808b01dc18a402981ba0eea012cb7f0771007e20483f6802f0dfc5ec400f8c26176a003c0190052001c00f806d0c3a009422f844f08b6115c7728483001e21843e08017056a0a140e840178032003c00f8029000e1f04036886108be115c227845b0c3a3b942418025050a005a007c06d0052007c30e80071dca07340e78273004a01142d2800f07d60cd43b2875b1e4e1a5414281c8801f09cc012806d0052007c30e80071dca073c0e680450b4a041421384f70b760a6c13b876d104a1d4c3de809102be3c9c34a868f0c8204e434380a71bee0954030805f08c202e40d0800f087501163bb833510bd005e0128e27089e005c75782fc803f011400f4025804a01160418006804b001c0228025011a09aa012c045004a001c049808d07922092049c16d02d6024c1158f51045605b40fc831a812709cc022829b1092380c349868f0d0219bc0498045066a01b43fc834d0fc1024e0488179036a1ca412585e7042101b60468006808b00641398029003e1874003829b08be113c22d84570eba023477284830eb601140bc834d0ebd01163b6816d02d601141258d5305f2353a022c76d02d6350417c8d46804b073400fc029000e007c30f8c730eba1fb4003808d066e1f8200fc29b035a074a003c029000e0fe400381cb0052007c19c8a710eb9007e003801f0129001e00f8007106605bc418400782da00a47ac800705b2007c012825f1036011419c82d0808b05b40148f59010e0ccc407402582da00a47ac800705b2007c03687a4803f0114003801f02da00a47ac829b039a073c168802505b2024c3c48781049605e411682e10d261a3c340866f0422179c394409384be202a012c1cf00522d8c17981cd09ee0114003801f02da3d642dd829b004a05ac418878b10121edc12581791aa610ec38787190d6619840668d4d062a0c346a78d5107de0b7a022c045012e024c0e687f50fb608e419387f4812f01142038830812701140498833012b0f843f64093808a05bc014843f14e21f52036c33306721e4404382d0808b01143c3834d0f090116014800702da3d6412f82a0800f05b40148f59014a) (ReplayFast.packedGroup 6 0x3dba090c57f0aee04820ebcd830bfa0e8c1d2849b15f10486090828903ad16f619b8333117104d609a831c810b02144d845b18b6228aa13dc27b082516d65088a7f13ed16ce4c4826511f116c653f89fa889f27145aa8fe3089d16be1f483fd147d16964fd8a3104ca2482299c3370a650bb627f8e8905d9168e08e84fe8b3f064c6c6401f803e24e2226c1931c7110c64d7890b04ca272a060c5ff089902f605e80c088370c3c1918682859b106c16683850861156e53684590ab50f6e1ed811a898f270c4a484a11381103620682ee868f0d1c537440d898e1032126c24d11c623a41978a4e85a711b4169459b939222dc19c89c68b27395469583871cf90ffe1ff83fd1255093612688e6868f199c1a3458193ea28422b7c26513d1154609a8322850f38dc68183851c65084e310828684231544109413f81b20842069c13f01a5105e1bf8416869711cc1a5456d8a2608322b0c03f15ed056e0ad8e84842b184410a455f879a0c1c22482ef0046112c1ae41e182ee0782061c0c31d1503962b180e482632d24098455d800e04722a1c0a301990dd618082f51be509ee1ba827a8827150c20985e88aab01fc1c544db8602136a2a1ce531cb20e1468742ff85fe150a2a9c2390e8909ee1bd827a8a9f274c4d98265121d07ee11c81fa885f10bc25c443186da10c472842ff85fe0c0c6f0454d82f625f22a3cdd1060237122a1ce0706023772060c0c1019914f647c898904ca25aa29cc53912b2099412f89688a73240c47a88f683d707ac12b4531948a24944ff8689124a3e3c4f6452b94060ed44fd429d853a2692290c25f13e50d161a286e28a3725ac4ca817913b1145e0be8f4688373d2420d8e4d05990d167e683448a2b24244d682651389144605f82be868b0d141fe83ff126506960be81a48a1f052c0fa450b85b23ba2283c5110401140617c8ca689df0a247d144eb8466270a271caf30ba9138658e8c9c89bf137c0cd81991941137e6e7819d191512b6256819b031e35ba26ec38706e6384a26dc471187e134a26cc7170d4629ba26bcef7191913560028174899b138c272820f036113260bb818703c3076c0f041a3834610e2013c95b12a626044bf802712f90a1670c8d071c7e0a146d644b79312260c20288f8895b355c0c98dce87bf01ac1ef44ab84020d6c0bd44a983ea07e224ac4051241122e64a8483833a3812208c385082110ce0f2843287eb089452d8a5507ea24c2112c699044911de4b9898f12c623f423ac613171111ae144853c88c735640c98dde88c3063c6c542eb800e00642e9422f920223cc11788f6829b05341758b531255117e2fa860509fd11762f785bc88b70c2477343bb8072121c0c983ba88ab111c229853c80f701ec03582f080df1314037831316ba2a9a227c9bf1e8226b202bc057138608cc2c0414f92ae25dc11789908283101c7bc40f38282053c079442f9eaa3f6a13dc4131a65052e13d811f029610ba226c5f70996101a21fc2a11e5510e600082ca830b0b640c24283850622ba219c2391ef110c61c182cc88370b341c38f4886ab0d5420d442f8b6202e20dbc15f036e178437e442d924225745178a2b126a28a2215c0bf1e5510a62148383070a378a214cddd070e3822213c38119e5105e1c383851ca5104e1be837f06f23972208ccf31c120dcc6fc44078ac2157405c429b91c6101a0b9c61b035a0a6c2bc817300311036264811e880f0cd447744038bca395a1fcc9a90e110fde5158b5312410fbe24d871e87c314dc084c61b0ba5040e0c58109020603321e3c147078d0f662fb85ed0b250f2e094812701990f260b18ea8878f04fc095416f82de04821ddc46b0d090e3e07580e701990e3608480cc815f02bc05480cc82671bc437686d30dbe0e341c785e102660f1a1dcc04916510eae30d81050ba10e7e13d81eb00ea00b21c5c0d11db10d8e23b8acc869b11cc23b8d36865b1d14284848f09710c9e27d8b4a863722c4197897a862b22fc19789dc833f08b40bc819e85fb0cbc4cc42f793f22322143c27b050e047a175c40507da248a170c10f005906be75181ae85bf04fc7c0427d84fa036406642dd8e7a14720cfc19f0cca380a09ec1e502790b6602a805101990b5e23c8cd485ab2c341ad42138c1e08c425082130cfe15b2168c557077a1652166c2cd05a2349c1c08d0c85a30da41b58d16859b2da469940b5816a29fa02bc945138608bc4a340018002015a0d1c00103450b0e0008e22858300041ec42bf8002157a156c00109a90a4e0008292854f00042774173800205ca03ac00100e90a86000851485130004287427180023c1a129c0011341093e0008f0a846f00042cd40bf800202fa111c0011d6907860008f30834b000477c4121800204820aac0010e55052e000886a823f000430340cd80020552065c233076a29fa05acfcf046d0036248900880030034000825308660a8405a865315e22bb417a831314de1a6c3598b3f15b902d6328800d854200340008371019a10cc129811f0ca602d460686af17e102d600080b506020bd460440b5816a00040068371006e0a9c35286490296032c5fc414b800200dc0068371054e1a9432480cb000200341b88037054e1a6c35980b5023e10cc129865317be0c4c59f8b56816b093c08f400d819a10cc129811f0ca6000401b82a30512))) (q (ReplayFast.packedGroup 6 0x28f44508a4a810b0e642154083890e05fa00fc083003d02062f885f90ba501f6515899b13be067c4fd401f815a007c0b380f501aa035c292406b839e30ba00fc0ad003e020403e80070271016e0cd8199195d007e00f824504861624074822b075a073c0438f85015e2dd402d826f010a0d144df405b8212175c1eb841c804b177c17c8301033a329a00fc00701d2021c0578149046a018c04080a90396070c0e784bb01e208ac1d68167077e131c1578025047207dc02d8187025e01ac08980bf083a007c5e7847706e2141c47d4025800e02a40e581c3048e009405e8ad90b8505260a480e9010e02be7c28063015d05260e18087028e059c0a48285017a05b407885d1047204bc1ed83bf00b7016c15781868ba3131c14281cb15b2051c0b38149017a05b407883bf0b87016c09744c7810e0f6e0e782d8804b0e44478824d07b60092142c0871f0a073c25d81cb0402131c14282251eb214522dec4250b6f063c3234407880e25f21eac3d51afd0fe623384f907f22b1a07ec47901f90dc66828e2d1c2e0dc430245819bba026467944df8b0a12ea245c4df091509de223827687ef0fdc2d8456f831e35e22a8c459027d153e70d8ca300ce35c2292c007025d11a623485248a8f151c71f45258ace1492280c50119610b861b68dd88307060c098411384ae044c170444d889a35b22a3cd071e2238ba1b9ce371c560dcc681435f86be080a26fc1990336331226cc4df09b1150e19a854e80f301e42a8427b875a09ea09bcb1f026d040e0b58102873f05b41cf41d180ee0742175c61b05d5084e109819d173514ce2a38b9a82bf057c4524321809a0a92126c32111e209321b3c36706fe38c2271cd291cf60dcc73742a98552233a14dc29b048d12861c2853280f7051c191807a8813026c1914407945a12845174137800e2b8c09b418183023efa19bc5b71d1a0cdc19988da87f70d5c0bd43f188120fec49243ed87da28c216ccb6f0b020ccc510425f80fe022401641d980fe02240b181d8844b269c4d6825f1211007e11283f1003d0a6e20385b2849b0c7c18e809f1749086e16c821b0a850726126829b03910216042809509c60b32299c38119f5147668583831c39054e0a9851d0ade09241318152853b332c0c88d8a812b025414e8904865322c44c283391305072629988ed065223ba04dc09b039116de7478a128b67314c123459b847e12ea2c1cc77032632ba2bdc8cb1152097c46145479596191a290c3950be514762908a0487eb2c7470b41bf837e074a00fc225003e0fd21f6c3ed145114365d98e168a0f0ccc47f44e38e7a147412c82570a322c5a26dc50d1a090fc61fa83f1081224fa227ccb3032235ea21dcfc70bfa174220ac5831fed0f964e089bf067222d216ec2dd1fe50dbe1b7859a87771474283835c86df16f431542a9918e097c45640f38552134a04bc0f3012e2e844a44213983a3d7c692836f1a25025e04b80f301c5068626085f481e703cc04b80f90b0a12c42578621000e080c2dd809701f215ec25884af075a073400384fb049e084c0d0844e86eb18742714349882a270a04bc09705db001c2e1428386020d22117c4db13c9053e492832f123d025e21d814f0c3a025c271414f829e073421d85fa829f10ec79e81cd012e2e8427b8af305fe097429c83ba812f10ec04b82830bd2117421187450b46015a04bc2830bd203e41d68f3d08760c2c579845d0e8a015c5d081f904ba168c1178ff3029e14e41f2809712a90a0e21d8ba1050617a41ba807705da25e44b5861d0b66151a1bac37512f10a0e21d8ba10bd203e41d682df1e7a0f9c0e784f705e60c2c2db8af3081e09745c08a7f050516ee08285d289b7101c3a2446b89220d4221dc0f9039a13f427d81cf08760efc586800705be03cc23584ef00ae23441918395084a26ea21dc5eb039a03e41df8b0d00ae2aac7d1808d05e613ec0e784f705be136c2dd85d706163ac421d831a89b703e41df8b0d00ae13dc26d87f10a7a374a2f5c00701f213f427d83bf161a11ae1df8e5b1e7a03cc10181f908f611ac1a881811e3e12447f98b8e8b87022403f80d11e5d136e60285eb0986136a160c397058114d679584248a5f1884003852f0a6a049427f45919632383c2e18e06899b2894470832f1489038e00384cd0b21016e071805a8c2b130c2fa460f98d20e1c661405b813e016a214c8a31165109e2148ceb084e33e2306c4c30e4d182e03c82ee85ef0bdc4ff42a99daa0aa22d1c0070c3a168a303c079019916de6e78c8b1b8a355c01985b68777373c6e283bb1aad18164b88a7f1319025e4b080968877301426b83010875136e26d843b1bf615fa301cddf033a3232300c1c511e1037e0fa8ff301bd17ee22e8c0e8beb11cc5f281748be70a841ab452794d2149a2f6c9ff0466290a275c4eb1291045646a8a2b065e2862029c05302290016002817086eb0dd461e8de089b32c246e2443b980a135c26c843a8bd734ec0c88c828a17078428545e982d21894147431b8636260a21cc491087113ae27589ac8bcf068415f45e3963a376a2f0c323013e3dba2e5c5cb19d60dfc6f144db980a136c26b45dd84a602e22e8c4f30ba1176e4bc85d991620cd44c145d1814206fa2e5c37b06fa33e2296c0bd03e9149e57c83a8887b14b421e85268aff2f3464d43a385b2) (q (ReplayFast.packedGroup 6 0x29c68442c383763dba029c4e700a61b3a160c01f11a9076602f865d0e0215a41c285bf0879041632e87010209018e0ec845f1992018a15ec01f037d004e183801281e7130c07942b996560e8a0f0c5cd0b9e0782052c0a5199d0abe31084e8854f334c078819118c10a9604d831e853f020417d428789ba3d0a04ac15d0a96025205dc09302f5005e05d8017070a0db473840c3803e31e4061827082b3056439242858826105c13d83831cf509fe143837f06f238ea05fc467017d09d613a83891561099e75686770a0a099a13cc4fd0b1a12ca09ec9e3027a27ba139c01f07c908f601e823c84df159c23484410949098615984472011092e38087368027157c7578013002a156a0f5c47302e905861798f850bbd014602884a6821f043c0f5415f82c2007c0af4249828e106a090c47b02410916160843e81e711c407940538922014a10cc199090508162b585c880f30bbc03c82e883b713e442341a7834e184430989fe834f290c30c8a02832f27fc0b5c3391401040e1df80f68177005c27140419a6e01040538d168083010400f832901760864638847d008206441ce8cde817702ec638803d1a6a34dc27c81030cfa347c020804f07722b4468c4103817631c4064c3091f5102fe27c831305f209a41308710817702ec0ed8d34817734d405f8d19017600fc5878d3719ca130c0cb819d108e127402c82f90606347c6998077008a04a447881b9020502ee0e180ba817f01ec69a40bb91e2065a020c04118e202fc68b80331a6e3c0c352866108e202ec0b840bf99ca02ec05f8d370986010463884f7032e211c1228d34817f34dc26180bb008231c40e784f7038a180468c807b108e34d417983031ede015469940bb808231c405d819919f102ee05f8d35008231c405d819119bd02fe020819d18e1010606482191a6a05ac0268cdf009e346405f804109ee34dc0c9846d07421c1438486a71da61bd476e84d30622347c25f845a82d705ac68c821b017d05ae0e780c902d60a9468b416b9612086469a81930c02337a064c16b0192345a0b5c2f31f5103260e782a3017e032468c40bf9a2e00e410c8d3508da13dc05f82d3175902fe10c8d3503262acc66f40bb817607140d340bb9a6e09cc2498187042e00141028f6f003a02fc0b5821918e22c3c27d84fd049e00c423981750cae197c33b86a301763c0c6938d1708fa179a0d3cb0f037633940d3824904de00141258d0a834f34dc0d382738926166c0c341a7843231c40d68ce5098600c41a681a71d5a3e4a137c2170cd6077c00e82a70b1a13f47a64261890a1aa475186bd0572128c1d9833a848b0c0c7ff8d32847b013433e421b807a19f210ccfed1a2e08647f68b1d1a2d08661808d3683b713e469b419799be065c2438d3704e62b5202ac17703b62c7c0288055079507ee165832282f313b40bc41d984fe09e40e8c01f03a5072e00f8068835716446e98dcd0b7e3742058c51106ba02c4034414b800e07620a0c19b08c504e62618cf11db504ce2fb85ef03c202fa097c3af06860fa40998f64820b140c29440958c2608cc5734067800e14dc28b404391aa283419a8a2a801312ec7aa8096800b001401a8ce8800b00146aa80091b82121c0c9846d1b8613e455a400d803e31e2004c0051aaa33a400480431912007c7f68db708f20df419f8dbf01e200346d481ff1b72063c5668489008e22d432b8b0906562f22021c0051aaa0644021809505e633240338db6812b02540028d550086064403383011b85019e23c8ac0801300246448067199236da07ac01f019300ec63c40959fde36da033c00500ce3552004cfed176636da002c009000a37040e28dc3012a04e44b68db6812b370c5598c89006211cc56b4005956632240ce80310012363c0d681c503822a0c32b8dc31d5a130c0d38db109f225d4130800480f711b40ce829f1505002604a8dc108da33a401a817511e236e404a8dc101ea32240b58f71088e3f94228814101e236fc00f823d03a613dc67480351b8603ac06c848508da195c32f865b0cb23ab43538f0d0d463b4c75184a300f600240058db11b1e0324261812f04c6134203dc8f11b723f9453d804d090a05ac5c182bd04ea0c441d886d51b6e00f41898dbb00f6181c10d40f588da06748074095812a124c0fd8186812b124c0c38ec509763dcc64484fb09fa13dc0b584931ede01046e18473006207346d88d8f0986067c6db847d0b7603d40cc8da9017e052c0828094833f11c418080f28237091c08d874b072105e62d484ca819b02240cf807f000e03340bc85870715033606684df033d068e2f7880c833f007c0668e9b066d05fe00f833682f3033425d41678b9e173414485dc820b02340448eae819b02340e780cd11a1033e59283fa819b3fbc273861d00c603347a3825302aa3c22066c1051fde018c094812700fe02241f384e70c3a3b940e680070b9a0f4c0b380cd064a033c21c4167839e09c47f780fd09ce02841d1809704560c747ba83ad0a4214cc2d8410589ce187477280070bae175423d810503a212441e38324800b11cc00241498736068a09cc47d0739021604280cc825f130c0d541138a462d1c5934109823e086416140f5806218ca06bc2d505b901a600a801d00d1035602480a2817f08740c340af933e05e44f340a9861a175a043c9291406) (ReplayFast.packedGroup 6 0x274100823907322c5c1d2830d022e042c2eb895d029a38ca04ec321001603c454e8fed013a09fc2eb894b139a306c22685bf1865027601e800b01e203ac54e806306ce26ea02fc3250016090c01e80690562001c02f8307054a054202fc00b153a090c078827f1375002e137803d1d3e111c54e8fed015215942cb805f0016388471e8dd1090a00d40cd8b3c80171584005405f84c21052005c26f153a080c7f680a907b200f474f8449088e0bac232856500be027471c800b1b9902762df83851399002e13780351fda2a7401e8e9f08ca02a42b2805f0406066c38981d9013a195c71683211ada04240058daa80bf39046e98e3f00be066c32c8ea3064227546b940a9953a080c137803d05623fb418480a905e61fc47208e3f1c5213e401a81a0813b04141b14083813a137a005c6770cc6081c0ca80b30016020a00dc169051e17c42f4800706ca006c46b814b01ed006e00f801b01f631ec46e40f78bd20c6407b813d026e12ec71a819b067d04f60b4831904f903de0b4828f0bde03dc18c85e9051a0f744ae8137003e04f40f7c1ef11bd04f600f82ad027a0ce445888e1114e08c413188bf0866230209eca49130a249c131823102790ab64c18925148a08c413189e1086627b2146c5e904e509f607b895c838f061c0e3824684ef16141a883430cd20d1425d422989220e5479482c5003a3cac225851915561aec15642238b0a0d44248848f171d07ce6648ca3193a0c0427041b7836e25f20f7cfc5148d07ae0af8291123904de0f78c93015a07ac1798e0105f204dc6f641eb83d607cc6fe41eb9b9638042e281eb03fb00d405241eb9b2e38041a587190cc207aa0f9c5e3069e0ad20f7c1ef1bfe33247008ddb0602178a0f7ce01069e00c4541865f0cb61a8c7698f0304d2376c7438dec83db0d2c1c9871883c711cc6f040998b02026417041db860629820e9ccbd062632da0e4c28d0c4d06f601a81ec82f3010418882d682e70ef479540a5837a33ac6648cf702f233d467b846709f206f467581c908fe01040e98309061a33b467984c10b7e133c3888ea3014a33840b9823d18b9029667a8cf708ce13e466780a50741074e0de8f8519d507260de900319d506f60538cf681e70c040794137863a04da0bcc2f31f0a0c04675407183c60c4c03886aa82e713140ce82f903b5044e1da811282db0b3413d8f29072a00741bd858b077d05960038516829f17342e7811e828b1c8c169413b82fa0ab2098c94714fe253a095c13b0289049661a8e0c82130d6c586886481bb0d6448a8391003a03745d2822881ef036c07b41038ab21322068c007024a143a051c03116f502764ed80f1039e161423d8351155601a41a184e5091e09dc19682370951019e07c809d01463e640338166814703e42ae861d039e154c08f80690b4e07e204ec1cf00d207f40d18f470aa6169a03fc14f114d0066289807f0a763e6c0f781f301ba041c00e8023088e00640b1827d025601442e785cd1526058c04e8b0d0205027608481bd03a6139c051407f8032144c03f8541019a168a03fc0190a2605b404e841912221504176816502c601fc0938089044600b40f381d30876072204ec0190a26150428981f70261006600c82ed015a0334046852f066d00662c385790c363b94003801f011201fc046852f01a20db41a9817902e600642e6809d065504c60b18f991e6e0f1c7dc8f3900ea0e6401d8131009a089a05bc0b7073900be0178fae86570f1c19542858942147213dc27b08260a1416a8d2887630ec45228925081628aa1d8c3ff092a28c21d7c47b051202e21cdc1691fbd0dce559839a84a7094c25c433d815a04da042c3d10109059e72d8aab000e0cf423d8fa3172a059a18ec08906390d9e137836706e509fe13f826e87472bcc316439d806a2a621b5c03b024e09c21b2c03b01f1005e1b5801706ca01021b5c01709c601041b58d2082830504231439b85e603c41cd839d1f5205060a0856e873b0e6c17980f11f52118a1cdc0f107360c04163439b8602030e0c7819b1b11018e03180c2871f018c1c7439980c614b2058c0630161059e03181668293018c0a4410980c60422122c06304890e4603185f2871b018c1e5438180c6142a090c06302410dee031843e86e3018c21c436d80c6103205ec0630179069603181a4830b018c0c2434d80c60f220b7c06302dd00060318000857f018c15f42ad80c60ab2149c063052501d603180748543018c150428980c60a22138c06304e1094e0318252849f018c127422380c6088a0aac06302a9047e031811e810b018c042434580c618742d5825286872aac19e433f803e0ca216ac38305a90cee795806309ea0a820c1c49b03050b660d58950852f0a5c16c432b80c6058c1c64325807a003218ec0070aa90c461bd837d00810bbe1c38c6c85a7139c7e385e084df0b4c67d826f1992341a137c26f18be2a0c68482ef1a0a0c0c27c84730cb63b4c76d8ce285df0bbc1698f8519f50bbe169830d19f509be1698cfb05de0c341698cfb003e0c4417782f31a1211cc1698cfb1a0a0c2467f84c109f20c7402085bf099e1c4475187150e02175c01e800707f233f4027826f1a06098407883c307be080c4e7426f86ee09ba18ec2d3153a33ea188c19306423342177c2d31f5233ea174c06309dd0b561c0804085a7)))) (q (q (ReplayFast.packedGroup 6 0x7c51184e7148603ac0848323077e034a084c723059612643a240eb81d627c40f480d9161a158c103824d147a0b3c517835d07d20e9c7e183ad0dbe1bb47b240c7803e03744f284eb045608cc4c1831b00d6031c58682070c020f52063c97f0212031c39180970e8a0edc22e410981d6256c36782e3130204b44be40eb81b210cc59981d9028a117206ec1ef04660ca2067c405040a056a05dc8b10466237a049c15702ba2462040c08101c60542040c24302a101660b1834d06e100ce261803280af25741df8136808f011c0bd80f100562522023c17b008e07140998601171d011e11f817b039a03c40e2822b059a0f9c39d8f25042604c2010c28704dd0016031800519ae033c0ce802100b2015c7928dd703760074023857d038a12ea023c49302f6149c02382791e55015e02b827b043a29a411d80bb049e12ea02bc49300a205ec13d80930102015c10e8a69008e06ec16180dd003a0f3418f833a80af024c040817b1e4a375c0dd801d008e0dec2be839b00ad024e24984fd09f6011c10e857d038d016630080cf033a008402c80818b1a3d3404081c880b3062402c83ef0bfa033c0ce802102f609ec08f8093079e048c11f841f01023d32067c121196631841bf8caa80c703c4031404782f609ec150811f079e033a010c5930622171a002c17703220014023802100c6042204cc5c10131018e0bd827b01d600ec031410999562f54227402181fa064c0c8817701e20a9c01580a3195e113c1c28cad15fa06440c98caf045232942448295196213ec27e82a102120d6c1ab8ab1190e0f0465382350a0a13041898020821306440c98caf045232941c486390c7a1ac2023c00502ee109408b8427024a042400f84d709f613f4034804e800b0c440c9819102ee0014095804715fa042a023c4fb09fa011c085c0a70215011e01c82d5032205dc078802b054208a40a1838718de31ac63183011e06122402383470d360c4c353827518c9050e01c8cb7199a331c244804706023c0c1a3869b03a61a9c13a400582ee02942128117024a042400f83870452025c27d84fd000a37ac0348301048a0d1c1898df48257164c07882ef05390486188860e809f0dec15f8397009d042609285bd024204240cc812b02b2063c63b838718b504ae0a1801f00d204ac795855701ea3efa0acc199026b063c6404109824a16f40908143014a045c00f8109025701a40b9412189760492084c4d7070e15fa042c08506b903460468f848007141400182671f2501ee7068c9b00f637aa02bc057048e045a055c0a302e9019e00f8027001211ec07c80d3025600ec559806904e20c9c1968169037e13f4055834300ce0ba2055c4fd0512001c013847b0aee12bc06881f90241020e0698322806b00d430a40278b0e12ec01380070105009e066861d015608e40e6801f000e161c115800908f6147c24f8e5b0972094c24883450b5a06044ae83f704d604d40ac80271192032c46d40ab8b0e11ec488847b039a161c12380d9085d026623984d48107161c23d845504da042425a407981320292004c2230106007c03c82f30b0a0eb423d851f093e11ac1a88e5b097600241a1848f091a18741158345046e059c12981cd061e09241df82cf00ee0bc436480ab06820fdc09a826b07ea056412a426b9486280c4f88f63125105662b889670e6227f44ff89190de619ea09ac26b0ae21ccc34b813512ce05644534135923627fa03cc3510b0a115414b835108ae114c2c28e5b08d611ec25d8135068a01e2111cf8d0446005413b41e3963a32320efc47903c5070e24984b90103070c10180808387020413e81df0401020604081c3038a0dbc2eb830b049a325a02ac01f00a90206040849300a223c4191815084fb124c2d6844905d6063425d42558b5a1674633857b055215c4398868d078a0c141f488aa846b2eac2804155800e05f40aa422f8e9616ca0b7c45308b2112c0b78aaa83bb3b441174179862a2782035c06b0bb5042627e8108809f0f3c127404d94060994494404191e20b4a002c8d7009a36340088005003e03c4707818f046900160ee8e6301fa39fc02080350216235c027804d1cca363415581790d360014353863904aa0e241ad8e7883bb077401e8fed0cfa3a0c026859e83bb077401e8263803e08d6194846f0635077673181dd008239fc08583791f0a0c3474042318b6e14d2117c2831c4e0bd470d42219cb63d54117419f848207341394071991637246c88dcf00e2371a0a4c5f70291028e01c80a281630a8405840c381860b1a0a4c5ef029100ce019819e83b307941104125824a07641c38140840f0b8c1264125824a066c23041d9814a066c0c78cda834306846988d1306d234920d0cc7d07061b6205cc01f03420a5c1f38007066e139c0ec85ab0c3a3ecc173862d05120a6405c834505f507660ec8335142e0ff450641d983b2100447041d991d60ff447241af9fee1c8c04b41a18342283c1f48a0c83430cd419983eb11b2073c51d4195846a080c4db413d9992025a056c0ad1d8629ca08bc5cb026d042e20185e51a2a0dfc731410989f60eba082c007054903ee054801f18f503de7b78ba509fd039e4788497064502ce100829a8153007c46e409d835e1c4202fc1cd048d002e00f805f001600f474f844b05622a7407380eb01e20c9433e82710092) (q (ReplayFast.packedGroup 6 0x162000c05302c600040468297024e0404044814b0526026c087808d000201ac029812702c608e414b810102960a4c05081850112026c0688015039a08ac012802704023fcc0154025875a0a5c1f3845d17fe024c18b80250b6900060468000804300842d84001839a3c4c044806d052e014c1c68317049a049c0b180910222052400a89ab1f0a01d400081cd005a01ac2d980c5005700ac021406d839a091c06c829700a60e3404f810300a6005406c8163020204441df85630125014e06686c9078e01b4041823f00a602340448297038a139c083845d01ca103c47885511d21014e08680151cb62aac2dc824f0ac60544029808d1d2101b61e386c90132090c036858f1e2e054407a8e9c80db1884046806c813307140e68247019a1b240838015078e023414b802f00d6039c78b8099179e2ffc37480b903b503360b18fb8803f03340af801f0211037614284da818310ec05440af832e02ba041c239010501f60a685b080bf10c42a180dc800f0804003805f0b660b94060401f82ba01f200bc01f002d020600f808080ff007c03f40b3803e1332003c0070165045600f81788217007c5114109803e07aa081c00704bd040600f836a81e7007c2ec40eb803e0bda021c01f0085039600384088137001c04d40df803e045206ec01f0851030600380c081ab001c1c540cf800e083a066c01f0521011600f80448197007c58f40c7803e1b9a05bc01f15c502c600f84bc805b001c01640af803e2322053c01f116101f600f88aa80d300d40ce803080971cf40a940479be213e46f940399742019c5e68135193500d60f98031190a00d464e8039194613e407940359946321401884f905b600d413740198c421a2c78d81c50205005600c81cd0029006603380ae802b0634057849f0032029c1f3861d039e001c27d81c502ca06cc0d18fff02de070c05b8015012e017401d8ec318f6035446b80690e8a02c4025823100f9005e4fb89ff066a232200ac0af02ca029c1f38019031a02dc02380c7015e00540d3849f003208e400b89ff1232280c4ec852b146a085200bc0a707ce073c00b88db0196237a063c1a7039e235400b89fa808f02bc0b281c3014e3ffc0d1861d0366063400c8225045e011c010842c816f23e44c3896b08ea256a057c61d1d12168c0a840198176187405381270252073c06681cd038a0bb405780b70b9a00641c0845d0b4616ca05bc0cd053d02be297829e814f175c03383748107036405d8f2e8103029c47040178c3a005c04084ff000e04740a8408181020a0400a8017093e18740e78a23052e0c6c08a8083143e0ed406583e912ce287428f820881070cbc00b81cf01020574140801505161a3c18d866f00ce05440e281c31e8e031c2fb8d6b0aa6278200bc15d0502020400a828b0d261cb430e800709ce3a240b78067016e17dc2d685ab015e014c067895d0722005c1918b1b0e460edc00e813f019a091c1df84ab07ed005e0338e5b093e0a043058e9b077e0fdc04183e7002d020e0418a7f1486152451940cf8502005402b40af81020574140801505161a4c39680b70b5616b42fb861d1d12019c24f84e70d2a1a3406d85d707ce033c06e89bd134e3f0c2ba82cf068209347588f19044e0b7c05d80ae81bb187474480d380ce080a067c61d1d12019c040815d0502005414586930e5a02dc2eb83e70b5616b42fb849f000e139c0b780dd0472033405780df040102be14083ad01a602bc1358a7f019d037630e8e8901020a0405b85ab0b5a17dc023c24700ce00540e280cd0386039408d822f01a60edc02340d3875a0fda05bc61d1d12019c7a340af875a020e53f85731485020630e80070102139c74481550276069425884af07560b442b081af01050206003808102fa0f840a840a7839e034c31080b7099a3a2403380a71e660b8c04782d100a5029e05381cf011a02da053c0d3014e073c31084cd1d12262420f81c5008214244f380af045a357c12189c481a70574140801505161a5437980d3011a24ac5258a45042a28c2069c1cf016d033e2a589e0818f0bf44ce40b791c2285c19a8a44814f029c51c8a2b07e62912053c5af07d900c6018800b1c32029c71e40319c7a033c0f88473016e2e5c650803102e2195c35980c7130a35bc71281610c6e0cc459f8d9a816f09bc0678473194200c400f8d9b02ea195c75686b301a603740b08303008a38e408c8013016e38ba06ec01f167e3894068804481a707c471281a9062606b44788e1e819f11cc6508e1906020d82063cca109ee38f423980c71c320c0438e869f1da63b6c6cd40c79c7a328401f8d9b018e0bcc0b083031c72004c35c8546818f13dc018861481770234048409980122aac0fa820081272e3c1aa83be812300bc14b406d9d120a5a017c1cf09ce00ec63d4029839a0052011cf6701321974221824a8023008c00f8015002205ac46440238bda260a00ac4eb000e08ac00a822108f6080a00ac0111406279427581c508ba10cc4f481cf1192036411589950b46024450285a10c12005479781531232024c080802f0dda1ce406789fe802b1174559874480232794115801f000e13ac05d80dd018e290c511833509ce285400a8011003a01b404f8409146e3ccc15b8a3d025e28ba00ac01f1446139c0698015004601a401481e703060b7c6bf81fa81a7) (ReplayFast.packedGroup 6 0xbcc02a818b03c200540048102802b108405b856c800f080c0078003002a00345d081bb043e0bb45d98b1d05e6001c1f8848a802b07941d6800f0382000c1768b86802300440c880528023000c2c1400f802e0044120800e802300440018027001e147c79e8169030a00ba008c00300c2003a006c02d0007002c008819f002200a4006805d0006006c1b98b1c8023003c55988d7009200742798014801b08ac00688d71566012400b8033001e007412d84f10022033c0d84033801a2acc115801b00020dcc58e8140801b00ec0068013002a3f1c18c800e80430084007402f8072002a016c05b0c0500160028026805707e400b40298632004a013c203002d00960d0819b00f100067c28309061a00fc00a802b011a00040058cc9049a0ec45e740018002015a011c001015d008600080c0803f0004516401d80020af200cc001080d005e0008272802b00040544013800212ea007c00103a1002e000833e801304a405e4007829e108a000c009001e001c01d867d00922acc00a84f704c602cc08580b1002e08ac078838f039a000407f80eb003e002c01387250d2a193c009807f114209940638c3304de305c567873d006e010c306853080272a74003400b8012001c00b81cd01d6000400a80b30032004c0054019802e001c004806301bd005e0048023000e00240e680bb01d60054059803b04c62acc03384ad0027099403f400f801e090c06980e2801f0544004c02f000f004c6648013000e0064004858f075a0054059810b0c12127c11581cd004a007c075828b0d261cb40a8800f04720452003c01309f6002400c858f004e01cc00b81cd01de00840a3809f0142007415c84470922123c0458007005a03145c74021801200640e68013004a005c27d83ad004e08ac00a840f06461514185816d00f90076004801901de03a40e68013004a005c013822b002a051c028809f01160084367830b003a054c28a839f04ad007607e84f7006a037400e854e8043051c1d6837105920e5418783e7083e1cf40a98020802f004c27e80090032005401280b70196071407b81cd004a163c72d8aab075a009c1158029040208e4106814d002e16d405a8c4f03b900a603580fd09ee017c01a801d1f4d00660e280190012004c0208f250472054200cc1cd0012004c013801509ee009400c8153006a00a40198cc91f4e03f400e403392d623e425b820b12b500a65028a450c32020200cc009004a00640098cc90012004c01380fd002a145401a84f7003a3e9c70d80f3161100765658d3d0066359a00cc019003a002400980271992188c01280150e7a053420f850c803b00240098243004a007c24f822b002a013462781130b4900660048243002a069c0408a048027006400481cd002a0004009853d0486261c1158983131206dc053401380d2005400481cd0002054c579801f003208e4121822b189e012c0e28013010e053412c81d51e2e0eb421b8a7f0de2276428d81b48033002400081cd002a1454034894880272bcc12e40098026188400482af15e613fc74480e3036213940328ba101ee061c00e8ec515223cf412e4009802600641de80091992025c0a280238406054200cc0130c4200642cc84fe8033004c09e8621038a0064792855900ce1652009c02900460714664801311e22e8401f80150ac23e3410182d88027008c6648013039a00542b08f8515e60bcc046830900e23cf412e83e30a72053410c4023838a025c01e84fb09fa019c7b7804500460074212804f022d00f604b8601002a00f42408046807b016404b84d9039a071400a84550a7e061c774890701c200f40a94059812e18040e2801505e60bfc02a8f6f1dd2111c22a804789ee01ec052835f00460d241c38602808b109c011c0a3008a13dc5d98de300463712022cbb31bc100f60008f2e8007004c01e8045008e02ec27b81df1bc200ec056800d05e6375414a81c51ee6356403384891bc6364c6e284c30272000c2818da501ae3762023cde103be05fc17980671bc6364c6e285c103fa07b2022c013007a2acc0a0803b04c500f6009804500b200f402340578cfa0ee4054403d8aca00f41928fed08ba3efc02b403d864a04dc01e806d01b60ea42ff80fa80db15944ae4047808a004c01e804706120cf403b80d4808f0c940368fed008e37c46f28473090a128c3848ed31b2a3b6c18185611bdd01b60368325026e01bc05f8193047a356a037c32505f23fb46f48d9900de08f46b0406d85f204dc7f6806d00ea38342cb8083141a0dfc0524083861a381421a8377150101d67f6806d08e601d42228b151c0a1714005407588e61c643308acd014901b627c809d04d101660648a9d014a01646fa85611c1206f4005405980b2098454e803d1fda01b403a83a30d9e06ac05940758152041406281ff04e501b6159844b0396086c0768049010901662b08a9d00b200f419281cb020a037a02cc411014901160098fed007a08f40618262802732640098c8f008a325401a81bd0149004e02c8c8d00260c240ca404580b21584646401380b2323464c830305f232546478b150026011464d8c910232029415d803480b332641518c8d0602078a029c19d1af1001611580048087308c1be8c168057158412885d6804b02340bf800180a6058c080800104860544310808f09ce3a24191858f1e2e))) (q (ReplayFast.packedGroup 2 0xc47278d9f1cbd003e005800703ee08e4006854c8017003c0e080230006001c0fb83ad00160024121800d042628bc4ef82c100320252006c0c507761cf47f940098006001c5d480ab0cbe1a8c051821717fe3c0c0084007802e000c07c8203001e000c003800b174206e416e8003174200345d98b1d004a) (q (ReplayFast.packedGroup 1 0x600080170006004c12180d30007005c0018007175202ac32e870103ee0754005800f000a00241218bb3001a007c00881d7144e28bc4ef80190422) (ReplayFast.packedGroup 0 0x10056005c12082390041))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21667 : (runProg 6 (evenMask 217) (s21667,get4 s21667 0) p21667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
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
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h70 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u94 := (R u88 (R u86 (R u70 Z1116 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s21667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4454 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5714 u36 36) u100 100),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2362,Z6619,Z2362,Z2362⟩,⟨(R u127 Z3258 127),(R Z7680 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R Z4664 u106 106),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1606,(R (R Z5848 u106 106) u112 112),Z1606,Z1606⟩,⟨(R (R Z2593 u82 82) u118 118),Z6778,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3575,(R Z7851 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z621 15),(R Z5071 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1936 40),(R Z6156 u74 74),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2912,(R (R Z7122 u74 74) u94 94),Z2912,Z2912⟩,Z3774⟩,⟨⟨Z962,(R (R (R Z5272 u36 36) u84 84) u100 100),Z962,Z962⟩,⟨Z2153,(R Z6442 u118 118),Z2153,Z2153⟩,⟨Z3109,Z7389,Z3109,Z3109⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4514 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,(R (R Z5765 u36 36) u100 100),Z1388,Z1388⟩,⟨(R Z2399 u106 106),(R Z6668 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3295 127),(R (R Z7703 u94 94) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4724,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5970 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z6836 u94 94),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R Z692 u6 6),(R (R (R Z5150 u36 36) u100 100) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z2027 u104 104),Z6255,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,(R Z7158 u74 74),Z2968,Z2968⟩,Z3843⟩,⟨⟨Z1037,(R Z5509 u26 26),Z1037,Z1037⟩,⟨Z2230,(R Z6514 u94 94),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7448 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z4560 u36 36) u100 100),Z88,Z88⟩,⟨(R u76 Z1432 76),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2515 49),(R Z6695 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R (R Z7732 u94 94) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4839 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6875,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3692⟩,⟨⟨(R u79 Z745 79),Z5186,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2083,Z6291,Z2083,Z2083⟩,⟨(R Z3015 u106 106),(R Z7299 u85 85),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3878⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5548 u26 26) u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2295,Z6552,Z2295,Z2295⟩,⟨Z3195,Z7631,Z3195,Z3195⟩,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨Z153,(R Z4606 u112 112),Z153,Z153⟩,⟨Z1504,(R Z5813 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2539 113),(R Z6738 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z7767,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4867 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z6120 u74 74),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z7070 u74 74) u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R u15 Z768 15),(R Z5253 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2137,(R (R Z6342 u85 85) u118 118),Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z7340,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4002⟩,⟨⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5613 u36 36) u100 100) u112 112),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2344,Z6587,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7650 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4386 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4470,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1344,(R Z5749 u112 112),Z1344,Z1344⟩,⟨Z2366,(R Z6624 u118 118),Z2366,Z2366⟩,⟨(R u63 Z3265 63),Z7684,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4684,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R Z1630 u24 24),(R Z5858 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6817,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5105 u26 26) u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u70 Z1957 70),(R (R Z6162 u74 74) u118 118),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u49 Z2930 49),(R (R (R Z7126 u74 74) u94 94) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3795⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨Z3113,(R Z7395 u118 118),Z3113,Z3113⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1393,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6675,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7711 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4761 u106 106),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1735 u36 36),(R Z5988 u94 94),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2671 u36 36),Z6842,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3644⟩,⟨⟨(R u70 Z712 70),(R (R Z5155 u36 36) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u40 Z2033 40),Z6264,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2989 u26 26),(R Z7163 u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3854⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5525 u26 26) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2240,(R (R Z6526 u94 94) u118 118),Z2240,Z2240⟩,⟨(R u127 Z3152 127),Z7577,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1447,(R (R Z5787 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6702 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7747,Z3420,Z3420⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4849 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1814 u100 100),Z6019,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6881 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5225 u26 26) u36 36) u84 84) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2104,(R (R Z6306 u85 85) u94 94),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7306 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3884⟩,⟨⟨(R u88 Z1218 88),(R Z5556 u26 26),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,Z6558,Z2319,Z2319⟩,⟨Z3200,(R Z7635 u94 94),Z3200,Z3200⟩,(R Z4316 u26 26)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4618,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5822 u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6743 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7807,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z601 76),Z4873,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1918,(R Z6131 u74 74),Z1918,Z1918⟩,⟨(R u127 Z2841 127),(R Z7106 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5257 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2141,Z6410,Z2141,Z2141⟩,⟨Z3086,(R Z7345 u94 94),Z3086,Z3086⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z1265,(R (R Z5653 u36 36) u100 100),Z1265,Z1265⟩,⟨Z2349,Z6592,Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z7657,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4400 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4482,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1363,(R (R (R Z5757 u36 36) u100 100) u112 112),Z1363,Z1363⟩,⟨Z2372,Z6655,Z2372,Z2372⟩,⟨(R u63 Z3270 63),(R Z7689 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4706,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1659,(R Z5883 u74 74),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6823,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩,⟨⟨(R u79 Z657 79),(R Z5114 u26 26),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,(R Z6167 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z7133 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩,⟨⟨(R u18 Z973 18),(R Z5312 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2212,Z6472,Z2212,Z2212⟩,⟨Z3118,(R (R Z7423 u85 85) u94 94),Z3118,Z3118⟩,Z4154⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4538 u112 112),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1403,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6683 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,(R Z7722 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5994,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2684,(R Z6846 u118 118),Z2684,Z2684⟩,Z3651⟩,⟨⟨(R u15 Z730 15),(R Z5161 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z2040 40),Z6276,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2995,(R Z7167 u74 74),Z2995,Z2995⟩,Z3863⟩,⟨⟨Z1142,(R (R Z5535 u26 26) u106 106),Z1142,Z1142⟩,⟨Z2245,Z6536,Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z7587 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4200 u26 26) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4584 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1467,(R Z5796 u106 106),Z1467,Z1467⟩,⟨(R u113 Z2530 113),Z6707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7758,Z3460,Z3460⟩⟩,⟨⟨Z512,(R (R Z4859 u36 36) u100 100),Z512,Z512⟩,⟨Z1873,Z6026,Z1873,Z1873⟩,⟨(R Z2775 u22 22),(R (R Z7057 u74 74) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3718⟩,⟨⟨(R u79 Z753 79),(R (R Z5234 u26 26) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2109,(R Z6318 u85 85),Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z7328,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3907 u84 84)⟩,⟨⟨(R u88 Z1228 88),(R (R Z5581 u26 26) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2328,(R Z6563 u118 118),Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R (R Z7641 u94 94) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4628,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5829,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6747 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,Z7836,Z3540,Z3540⟩⟩,⟨⟨(R u76 Z611 76),(R Z4898 u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1923,(R Z6140 u74 74),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z7113 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5261 u84 84) u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2145,Z6416,Z2145,Z2145⟩,⟨Z3095,(R (R Z7351 u94 94) u118 118),Z3095,Z3095⟩,Z4020⟩,⟨⟨Z1285,(R (R Z5670 u36 36) u100 100),Z1285,Z1285⟩,⟨Z2353,Z6600,Z2353,Z2353⟩,⟨(R u127 Z3250 127),Z7664,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4420 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4500 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1371,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1371,Z1371⟩,⟨Z2394,Z6663,Z2394,Z2394⟩,⟨(R u63 Z3274 63),(R Z7694 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4714 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5958 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6827 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z671,(R (R Z5138 u36 36) u100 100),Z671,Z671⟩,⟨Z2019,Z6244,Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z7144 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩,⟨⟨(R u18 Z984 18),(R (R Z5465 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2219,Z6491,Z2219,Z2219⟩,⟨Z3122,(R Z7431 u85 85),Z3122,Z3122⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4550,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u76 Z1423 76),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2509 49),Z6688,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R Z7727 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4822 u26 26) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1786 u36 36),Z6000,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6858,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3668⟩,⟨⟨(R u15 Z741 15),(R (R Z5174 u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2050 40),Z6283,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3006,(R Z7294 u85 85),Z3006,Z3006⟩,Z3873⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z5543 u26 26) u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6546,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3175,Z7604,Z3175,Z3175⟩,(R Z4212 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4594 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5802,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2534 113),(R Z6712 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7762,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4863 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1892,(R Z6108 u74 74),Z1892,Z1892⟩,⟨(R Z2779 u22 22),(R Z7064 u74 74),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3726⟩,⟨⟨(R u15 Z761 15),(R Z5247 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2131 u106 106),(R Z6334 u85 85),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z7333,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3980⟩,⟨⟨Z1248,(R (R Z5598 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2338,Z6568,Z2338,Z2338⟩,⟨(R (R Z3229 u94 94) u118 118),Z7646,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6774,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3557,(R Z7842 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u40 Z1927 40),(R Z6150 u74 74),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u40 Z2871 40),(R Z7117 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3767⟩,⟨⟨Z922,(R (R (R Z5268 u36 36) u84 84) u100 100),Z922,Z922⟩,⟨Z2149,Z6430,Z2149,Z2149⟩,⟨Z3101,Z7359,Z3101,Z3101⟩,Z4032⟩,⟨⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5709 u36 36) u100 100),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2358,Z6612,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7674,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4456 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z5715 u36 36) u100 100),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2363,Z6620,Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z7681,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R Z4672 u106 106),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R Z1627 u24 24),(R (R Z5849 u106 106) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z6781 u85 85),Z2594,Z2594⟩,⟨Z3578,(R Z7852 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z622 15),(R Z5072 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1938 40),(R Z6158 u74 74),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2920 49),(R (R Z7123 u74 74) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3792⟩,⟨⟨Z963,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z963,Z963⟩,⟨Z2154,Z6446,Z2154,Z2154⟩,⟨Z3110,Z7391,Z3110,Z3110⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4516 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,(R (R Z5766 u36 36) u100 100),Z1389,Z1389⟩,⟨(R (R Z2400 u106 106) u112 112),Z6670,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7708 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z349,(R Z4754 u26 26),Z349,Z349⟩,⟨Z1712,(R Z5972 u85 85),Z1712,Z1712⟩,⟨(R Z2668 u36 36),(R (R Z6837 u94 94) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3639⟩,⟨⟨(R Z693 u6 6),(R (R Z5152 u36 36) u100 100),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z2028 u104 104),Z6256,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R Z7159 u74 74),Z2977,Z2977⟩,Z3847⟩,⟨⟨Z1038,(R Z5510 u26 26),Z1038,Z1038⟩,⟨Z2236,(R Z6515 u94 94),Z2236,Z2236⟩,⟨(R u63 Z3137 63),(R (R Z7451 u85 85) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u76 Z1436 76),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2518 49),(R Z6696 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z7736,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z450 65),(R Z4842 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1809,Z6015,Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z6877,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3694⟩,⟨⟨(R u79 Z746 79),(R Z5189 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2084,Z6292,Z2084,Z2084⟩,⟨(R Z3016 u106 106),(R Z7301 u85 85),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3880⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2300,Z6554,Z2300,Z2300⟩,⟨Z3196,(R Z7632 u118 118),Z3196,Z3196⟩,(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4608 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1510,(R Z5817 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6739 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7768 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z556 79),Z4868,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1899,(R Z6122 u74 74),Z1899,Z1899⟩,⟨(R u127 Z2834 127),(R (R (R Z7071 u74 74) u85 85) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5254 u84 84) u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2138,(R Z6346 u85 85),Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R Z7341 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4004⟩,⟨⟨(R (R Z1260 u17 17) u26 26),(R (R Z5614 u36 36) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2345,Z6588,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7651,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4388 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4474 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1355,(R (R Z5753 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2367,Z6627,Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z7685 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u86 (R u70 Z292 70) 86),(R Z4694 u112 112),(R u86 (R u70 Z292 70) 86),(R u86 (R u70 Z292 70) 86)⟩,⟨(R Z1631 u24 24),(R Z5859 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2619,(R Z6818 u94 94),Z2619,Z2619⟩,Z3602⟩,⟨⟨(R u79 Z647 79),(R Z5106 u26 26),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u70 Z1959 70),(R (R Z6163 u74 74) u118 118),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u49 Z2932 49),(R (R Z7127 u74 74) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩,⟨⟨(R Z967 u84 84),(R Z5289 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2191,Z6455,Z2191,Z2191⟩,⟨Z3114,Z7396,Z3114,Z3114⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4526 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6676,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7718 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u70 Z390 70),(R Z4764 u112 112),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1736 u36 36),Z5990,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2672 u36 36),Z6843,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3645⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5156 u36 36) u100 100),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u40 Z2034 40),Z6270,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2990 u26 26),(R Z7164 u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3858⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5531 u26 26),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2241,(R Z6530 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z7584 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1452,(R (R Z5788 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6703 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4852 u106 106),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1815 u100 100),Z6020,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6882,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3701⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5228 u26 26) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2105,(R Z6310 u85 85),Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z7321 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z5558 u26 26),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2321,Z6559,Z2321,Z2321⟩,⟨Z3201,(R Z7638 u94 94),Z3201,Z3201⟩,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z4619,Z194,Z194⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5824 u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),(R Z6744 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,Z7814,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z608 76),Z4875,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1919,(R Z6132 u74 74),Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z7108 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z6411,Z2142,Z2142⟩,⟨Z3087,(R Z7348 u94 94),Z3087,Z3087⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z1267,(R Z5659 u112 112),Z1267,Z1267⟩,⟨Z2350,(R Z6594 u118 118),Z2350,Z2350⟩,⟨(R u63 Z3247 63),Z7659,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4406 u26 26) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4484,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1364,(R (R Z5758 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨(R u63 Z3271 63),(R Z7691 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4708,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5895 u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6824,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨(R u79 Z658 79),(R (R Z5128 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1978 40),(R Z6168 u74 74),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R Z7134 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩,⟨⟨(R u18 Z974 18),(R Z5447 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2214,Z6480,Z2214,Z2214⟩,⟨Z3119,(R Z7424 u85 85),Z3119,Z3119⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1412,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6684 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7723 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z406,(R Z4815 u26 26),Z406,Z406⟩,⟨(R (R Z1762 u100 100) u106 106),Z5996,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),Z6847,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),Z5164,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z2044 40),Z6278,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2998,(R Z7169 u74 74),Z2998,Z2998⟩,Z3864⟩,⟨⟨Z1145,(R (R Z5538 u26 26) u112 112),Z1145,Z1145⟩,⟨Z2248,Z6538,Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z7592,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4586 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1470,(R Z5797 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6708,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,Z7759,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4860 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1881,Z6027,Z1881,Z1881⟩,⟨(R Z2776 u22 22),(R Z7058 u74 74),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3719⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,(R Z6326 u85 85),Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7330 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3939⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5583 u26 26) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2329,(R Z6564 u118 118),Z2329,Z2329⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7642 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,Z4360⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4632,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6767,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3542,Z7837,Z3542,Z3542⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z5060 u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1924,(R Z6146 u74 74),Z1924,Z1924⟩,⟨(R u127 Z2852 127),(R Z7114 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z5264 u84 84) u112 112),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z2146,Z6418,Z2146,Z2146⟩,⟨Z3096,(R Z7352 u94 94),Z3096,Z3096⟩,(R Z4024 u106 106)⟩,⟨⟨Z1286,(R (R Z5671 u36 36) u100 100),Z1286,Z1286⟩,⟨Z2354,Z6607,Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z7665 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4502,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,(R (R Z5762 u36 36) u100 100),Z1375,Z1375⟩,⟨(R (R Z2395 u106 106) u112 112),Z6664,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R (R Z7695 u94 94) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4716 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5959 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6828,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨Z677,Z5143,Z677,Z677⟩,⟨Z2022,Z6246,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z7146 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u18 Z985 18),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2223,(R Z6494 u94 94),Z2223,Z2223⟩,⟨Z3123,(R (R Z7441 u85 85) u94 94),Z3123,Z3123⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4554 u36 36) u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1424,(R (R Z5780 u36 36) u100 100),Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z6691,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R Z7729 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z426 1),(R Z4823 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1787 u36 36),Z6006,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6861 u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3689⟩,⟨⟨(R u79 Z742 79),(R Z5177 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6284,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z3009,(R Z7295 u85 85),Z3009,Z3009⟩,Z3874⟩,⟨⟨(R u88 Z1162 88),(R (R (R (R Z5544 u26 26) u36 36) u100 100) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6547,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3177,Z7611,Z3177,Z3177⟩,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4596 u106 106),Z139,Z139⟩,⟨(R Z1496 u94 94),(R Z5807 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6732 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7763,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1893,(R (R Z6110 u74 74) u85 85),Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R Z7065 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3729⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2133 u106 106),(R Z6336 u85 85),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7334,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3982 u84 84)⟩,⟨⟨Z1251,(R Z5601 u106 106),Z1251,Z1251⟩,⟨Z2339,Z6571,Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z7647,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4378 u26 26)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4654 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5843 u106 106) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6775,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3559,Z7845,Z3559,Z3559⟩⟩,⟨⟨(R u76 Z616 76),(R Z5064 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1930,(R Z6151 u74 74),Z1930,Z1930⟩,⟨(R u88 Z2892 88),(R (R Z7118 u74 74) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3769⟩,⟨⟨Z934,(R (R (R Z5269 u36 36) u84 84) u100 100),Z934,Z934⟩,⟨Z2150,Z6434,Z2150,Z2150⟩,⟨Z3105,Z7361,Z3105,Z3105⟩,(R Z4034 u112 112)⟩,⟨⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2359,Z6615,Z2359,Z2359⟩,⟨(R u127 Z3255 127),Z7677,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4458,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,(R (R Z5716 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2364,(R Z6622 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7682,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4678 u112 112),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R Z1628 u24 24),(R Z5853 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3585⟩,⟨⟨(R u15 Z634 15),(R Z5103 u26 26),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1941,(R Z6159 u74 74),Z1941,Z1941⟩,⟨(R u49 Z2921 49),(R (R Z7124 u74 74) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2155,Z6448,Z2155,Z2155⟩,⟨Z3111,Z7392,Z3111,Z3111⟩,(R Z4134 u26 26)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4518,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1390,(R (R Z5767 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2401,Z6671,Z2401,Z2401⟩,⟨(R u127 Z3299 127),(R Z7709 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨(R Z1733 u36 36),Z5978,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2669,Z6839,Z2669,Z2669⟩,Z3641⟩,⟨⟨(R Z695 u6 6),(R (R (R Z5153 u36 36) u100 100) u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z2029,Z6260,Z2029,Z2029⟩,⟨Z2986,(R Z7160 u74 74),Z2986,Z2986⟩,Z3848⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z5521 u26 26),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2237,(R Z6522 u94 94),Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z7568,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4568 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u76 Z1439 76),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6699,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3417,Z7743,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z452 65),Z4844,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1812 u100 100),Z6016,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6878,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u79 Z747 79),(R (R Z5222 u26 26) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2095,(R Z6298 u85 85),Z2095,Z2095⟩,⟨(R Z3017 u106 106),(R Z7303 u85 85),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3881⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2316,Z6555,Z2316,Z2316⟩,⟨Z3197,(R Z7633 u94 94),Z3197,Z3197⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4611,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1516,(R Z5818 u106 106),Z1516,Z1516⟩,⟨Z2541,(R Z6740 u74 74),Z2541,Z2541⟩,⟨Z3510,(R Z7796 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z557 79),(R Z4869 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1900,(R (R Z6126 u74 74) u94 94),Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R (R Z7081 u74 74) u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩,⟨⟨(R u79 Z787 79),(R Z5255 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2139,Z6402,Z2139,Z2139⟩,⟨Z3071,Z7342,Z3071,Z3071⟩,Z4006⟩,⟨⟨Z1262,(R (R Z5615 u36 36) u100 100),Z1262,Z1262⟩,⟨Z2347,Z6590,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7652,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4392 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4476 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1356,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1356,Z1356⟩,⟨Z2368,Z6628,Z2368,Z2368⟩,⟨(R u63 Z3268 63),Z7686,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 (R u70 Z293 70) 86),(R Z4696 u112 112),(R u86 (R u70 Z293 70) 86),(R u86 (R u70 Z293 70) 86)⟩,⟨(R u88 Z1650 88),(R Z5863 u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2621 113),Z6819,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3613⟩,⟨⟨(R u79 Z648 79),(R (R Z5108 u26 26) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u70 Z1968 70),(R (R Z6164 u74 74) u118 118),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u113 Z2940 113),(R Z7131 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩,⟨⟨Z969,(R (R (R Z5294 u84 84) u106 106) u112 112),Z969,Z969⟩,⟨Z2210,Z6456,Z2210,Z2210⟩,⟨Z3115,(R Z7397 u118 118),Z3115,Z3115⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1399,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6680,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7719 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4766,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1737,Z5991,Z1737,Z1737⟩,⟨(R Z2673 u36 36),Z6844,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3647⟩,⟨⟨(R u15 Z727 15),(R Z5158 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z2038 40),Z6272,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2991 u26 26),(R (R Z7165 u74 74) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3860⟩,⟨⟨Z1129,(R (R (R Z5532 u26 26) u36 36) u100 100),Z1129,Z1129⟩,⟨Z2242,Z6534,Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z7585 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4578 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1464,(R Z5792 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6704 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7755,Z3452,Z3452⟩⟩,⟨⟨(R Z484 u26 26),(R Z4855 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1817,(R Z6022 u118 118),Z1817,Z1817⟩,⟨Z2767,(R Z6883 u118 118),Z2767,Z2767⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R (R Z5229 u26 26) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R Z6311 u85 85),Z2107,Z2107⟩,⟨(R u63 Z3031 63),Z7322,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3895⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5571 u26 26) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2326,Z6560,Z2326,Z2326⟩,⟨Z3209,(R Z7639 u94 94),Z3209,Z3209⟩,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4620,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5825,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6745 u74 74),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3524,(R Z7817 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z609 76),(R Z4879 u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1920,(R Z6136 u74 74),Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R Z7110 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5259 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2143,Z6412,Z2143,Z2143⟩,⟨Z3093,(R Z7349 u94 94),Z3093,Z3093⟩,Z4014⟩,⟨⟨Z1282,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1282,Z1282⟩,⟨Z2351,(R Z6595 u118 118),Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7662,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4410 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4494,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1366,(R (R Z5759 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2383,Z6660,Z2383,Z2383⟩,⟨(R u63 Z3272 63),(R Z7692 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4710 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5915,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6825,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),Z5133,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2015,(R Z6234 u85 85),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R (R Z7135 u74 74) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩,⟨⟨Z979,(R (R Z5454 u36 36) u100 100),Z979,Z979⟩,⟨Z2217,Z6482,Z2217,Z2217⟩,⟨Z3120,(R Z7426 u85 85),Z3120,Z3120⟩,Z4158⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4544,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5776 u36 36) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u40 Z2465 40),Z6686,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3326,(R Z7724 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4816 u26 26) u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1763 u106 106),Z5998,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),Z6851,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3663⟩,⟨⟨(R u15 Z732 15),Z5167,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z2045 40),Z6280,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3002,(R Z7171 u74 74),Z3002,Z3002⟩,Z3866⟩,⟨⟨(R Z1150 u24 24),(R Z5541 u26 26),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2254,Z6539,Z2254,Z2254⟩,⟨(R u127 Z3165 127),(R Z7595 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4208 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4588 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1471,(R (R Z5798 u106 106) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R Z6710 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7760,Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1886,Z6028,Z1886,Z1886⟩,⟨(R Z2777 u22 22),(R Z7062 u74 74),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3722⟩,⟨⟨(R u79 Z757 79),(R (R Z5243 u84 84) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2122,(R Z6330 u85 85),Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z7331,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3959 u112 112)⟩,⟨⟨Z1235,Z5589,Z1235,Z1235⟩,⟨Z2330,Z6566,Z2330,Z2330⟩,⟨(R (R Z3227 u94 94) u118 118),Z7643,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4636 u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6768 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3543,Z7839,Z3543,Z3543⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5061 u84 84),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u40 Z1925 40),(R Z6147 u74 74),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2855,(R Z7115 u74 74),Z2855,Z2855⟩,Z3763⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5265 u84 84),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2147,Z6426,Z2147,Z2147⟩,⟨Z3097,Z7356,Z3097,Z3097⟩,Z4028⟩,⟨⟨Z1287,(R Z5704 u112 112),Z1287,Z1287⟩,⟨Z2355,Z6608,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z7666,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R (R Z5763 u36 36) u100 100),Z1376,Z1376⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6666 u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7696 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4718 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6829 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨Z683,(R Z5144 u112 112),Z683,Z683⟩,⟨(R Z2024 u104 104),(R Z6250 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7147 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3830⟩,⟨⟨(R u18 Z986 18),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2224,(R Z6495 u94 94),Z2224,Z2224⟩,⟨Z3124,(R (R (R Z7442 u85 85) u94 94) u118 118),Z3124,Z3124⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4556 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1426 76),(R (R Z5781 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2511 49),Z6692,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R (R Z7730 u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),(R Z4825 u26 26),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1788 u36 36),Z6008,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6862,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3690⟩,⟨⟨(R u79 Z743 79),(R Z5179 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z6286 u118 118),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R Z3012 u106 106),(R (R Z7296 u85 85) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3875⟩,⟨⟨(R u88 Z1165 88),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u76 Z2278 76),Z6548,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3186,Z7622,Z3186,Z3186⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨(R (R Z1497 u85 85) u94 94),Z5810,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2537 113),(R Z6736 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,Z7765,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4865 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1894,(R (R Z6112 u74 74) u85 85),Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R (R Z7066 u74 74) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3732⟩,⟨⟨(R u15 Z766 15),(R Z5249 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2134 u106 106),(R Z6338 u85 85),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7338,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3994 u26 26)⟩,⟨⟨Z1254,(R (R Z5609 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7648,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R (R Z4382 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 (R u70 Z276 70) 86),(R (R Z4658 u106 106) u112 112),(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6776,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,Z7847,Z3560,Z3560⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R Z5069 u84 84) u112 112),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1932,(R Z6154 u74 74),Z1932,Z1932⟩,⟨(R u88 Z2903 88),(R (R Z7119 u74 74) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3771⟩,⟨⟨Z935,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z935,Z935⟩,⟨Z2151,Z6436,Z2151,Z2151⟩,⟨Z3106,(R Z7375 u118 118),Z3106,Z3106⟩,(R Z4036 u112 112)⟩,⟨⟨(R (R Z1337 u74 74) u94 94),(R (R Z5712 u36 36) u100 100),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2360,Z6616,Z2360,Z2360⟩,⟨(R u127 Z3256 127),Z7678,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4466,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1343,(R Z5739 u112 112),Z1343,Z1343⟩,⟨Z2365,(R Z6623 u118 118),Z2365,Z2365⟩,⟨(R u127 Z3263 127),(R Z7683 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u86 (R u70 Z289 70) 86),(R Z4680 u112 112),(R u86 (R u70 Z289 70) 86),(R u86 (R u70 Z289 70) 86)⟩,⟨Z1629,(R Z5857 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z6808,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨(R u79 Z645 79),(R Z5104 u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1955,(R Z6160 u74 74),Z1955,Z1955⟩,⟨(R u49 Z2927 49),(R (R Z7125 u74 74) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2156,(R Z6450 u94 94),Z2156,Z2156⟩,⟨Z3112,(R Z7393 u118 118),Z3112,Z3112⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1392,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6672,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3316 u112 112),(R (R Z7710 u94 94) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4758 u36 36) u100 100),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1734 u36 36),Z5982,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2670 u36 36),Z6840,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3642⟩,⟨⟨(R u70 Z706 70),(R (R Z5154 u36 36) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u40 Z2032 40),Z6262,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2988 u26 26),(R Z7162 u74 74),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3849⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z5522 u26 26) u36 36) u100 100),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2238,(R Z6523 u94 94),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z7573,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4572 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1442 u84 84),(R (R Z5786 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2525 113),Z6700,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7745,Z3418,Z3418⟩⟩,⟨⟨(R Z455 u74 74),Z4847,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1813 u100 100),Z6018,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),Z6880,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨(R u79 Z748 79),(R (R Z5224 u26 26) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2096,(R Z6302 u85 85),Z2096,Z2096⟩,⟨Z3018,(R (R Z7305 u85 85) u118 118),Z3018,Z3018⟩,Z3882⟩,⟨⟨(R u88 Z1217 88),(R (R Z5555 u26 26) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2318,Z6556,Z2318,Z2318⟩,⟨Z3198,(R Z7634 u94 94),Z3198,Z3198⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4612,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5819 u106 106) u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),(R Z6742 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,Z7803,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z599 76),(R Z4872 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1911,(R Z6130 u74 74),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z7101 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5256 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2140,(R Z6406 u94 94),Z2140,Z2140⟩,⟨Z3085,(R Z7343 u94 94),Z3085,Z3085⟩,Z4008⟩,⟨⟨Z1264,(R (R Z5616 u36 36) u100 100),Z1264,Z1264⟩,⟨Z2348,Z6591,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7655,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4396 u26 26) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4478,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1357,(R (R Z5756 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2369,Z6654,Z2369,Z2369⟩,⟨(R u63 Z3269 63),(R Z7687 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u70 Z295 70),Z4700,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R Z1655 u94 94),(R Z5865 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),Z6821,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩,⟨⟨(R u79 Z656 79),(R (R Z5111 u26 26) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6166 u74 74),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z7132 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩,⟨⟨(R u18 Z972 18),(R (R Z5308 u84 84) u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2211,Z6470,Z2211,Z2211⟩,⟨Z3117,(R Z7422 u85 85),Z3117,Z3117⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1401,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6682 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R Z7720 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4773 u84 84),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5992,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2678,Z6845,Z2678,Z2678⟩,Z3649⟩,⟨⟨(R u15 Z728 15),Z5160,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u40 Z2039 40),Z6274,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2992,(R Z7166 u74 74),Z2992,Z2992⟩,Z3861⟩,⟨⟨Z1141,(R Z5533 u26 26),Z1141,Z1141⟩,⟨Z2243,Z6535,Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4198 u26 26) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4580 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1465,Z5793,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6706,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7756,Z3456,Z3456⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4857,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1871,(R Z6024 u118 118),Z1871,Z1871⟩,⟨Z2774,(R Z7056 u74 74),Z2774,Z2774⟩,Z3706⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5231 u26 26) u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2108,(R Z6312 u85 85),Z2108,Z2108⟩,⟨(R u63 Z3036 63),Z7324,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3903⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z5580 u26 26),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2327,(R Z6562 u118 118),Z2327,Z2327⟩,⟨Z3215,(R Z7640 u94 94),Z3215,Z3215⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4624 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1553,(R Z5828 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2546 49),(R (R Z6746 u74 74) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7833,Z3536,Z3536⟩⟩,⟨⟨(R u76 Z610 76),Z4880,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1922,(R Z6138 u74 74),Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R Z7112 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z5260 u84 84),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z2144,Z6414,Z2144,Z2144⟩,⟨Z3094,(R Z7350 u94 94),Z3094,Z3094⟩,Z4016⟩,⟨⟨Z1283,(R (R Z5669 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2352,Z6599,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7663,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4418 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4498 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,(R (R Z5760 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2384,Z6662,Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R Z7693 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4712 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5947 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6826,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z660 79),(R Z5134 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2016,Z6242,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z7136 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩,⟨⟨Z980,(R Z5457 u106 106),Z980,Z980⟩,⟨Z2218,(R Z6486 u118 118),Z2218,Z2218⟩,⟨Z3121,(R Z7429 u85 85),Z3121,Z3121⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1421,(R (R Z5777 u36 36) u100 100),Z1421,Z1421⟩,⟨Z2477,Z6687,Z2477,Z2477⟩,⟨Z3328,(R Z7726 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z415 1),(R Z4817 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1765,Z5999,Z1765,Z1765⟩,⟨(R (R Z2696 u84 84) u100 100),Z6855,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3665⟩,⟨⟨(R u15 Z734 15),(R Z5173 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z2046 40),Z6282,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3004,(R (R Z7172 u74 74) u118 118),Z3004,Z3004⟩,Z3868⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5542 u26 26) u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2263 u36 36),Z6540,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3166 127),Z7596,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4592,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5801 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2533 113),(R Z6711 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7761 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4862 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1887,(R Z6106 u74 74),Z1887,Z1887⟩,⟨(R Z2778 u22 22),(R Z7063 u74 74),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3725⟩,⟨⟨(R u15 Z760 15),(R Z5246 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2130 u106 106),(R Z6332 u85 85),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7332 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3978⟩,⟨⟨Z1247,(R Z5591 u106 106),Z1247,Z1247⟩,⟨Z2331,Z6567,Z2331,Z2331⟩,⟨(R (R Z3228 u94 94) u118 118),Z7644,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,(R Z4372 u26 26)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4640,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5839 u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6769,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3553,Z7841,Z3553,Z3553⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z5062 u84 84),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u40 Z1926 40),(R Z6148 u74 74),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2859,(R (R Z7116 u74 74) u118 118),Z2859,Z2859⟩,Z3765⟩,⟨⟨Z917,(R Z5267 u84 84),Z917,Z917⟩,⟨Z2148,Z6428,Z2148,Z2148⟩,⟨Z3099,Z7357,Z3099,Z3099⟩,Z4030⟩,⟨⟨Z1318,(R (R Z5708 u36 36) u100 100),Z1318,Z1318⟩,⟨Z2357,Z6611,Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z7673,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4432 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1382,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1382,Z1382⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6667 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7702 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4722,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6835 u94 94),Z2647,Z2647⟩,Z3635⟩,⟨⟨Z690,(R (R Z5149 u36 36) u100 100),Z690,Z690⟩,⟨(R Z2025 u104 104),Z6254,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,(R Z7151 u74 74),Z2965,Z2965⟩,Z3842⟩,⟨⟨(R Z995 u24 24),(R (R Z5472 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2229,(R Z6510 u94 94),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7445 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4170⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4558 u36 36) u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u76 Z1430 76),(R (R Z5782 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2514 49),(R Z6694 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3366,(R Z7731 u94 94),Z3366,Z3366⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4828 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1789 u36 36),Z6011,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,Z6873,Z2700,Z2700⟩,Z3691⟩,⟨⟨(R u79 Z744 79),(R Z5183 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6290,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z3014 u106 106),(R Z7297 u85 85),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3876⟩,⟨⟨(R Z1181 u85 85),(R (R (R (R Z5547 u26 26) u36 36) u100 100) u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6551,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3194,Z7626,Z3194,Z3194⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨Z147,Z4602,Z147,Z147⟩,⟨Z1503,(R Z5811 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R (R Z6737 u74 74) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z7766 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4866 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1896,(R Z6118 u74 74),Z1896,Z1896⟩,⟨(R u63 Z2824 63),(R Z7067 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3733⟩,⟨⟨(R u15 Z767 15),(R (R Z5251 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2135,(R Z6339 u85 85),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7339,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3998⟩,⟨⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2343,Z6584,Z2343,Z2343⟩,⟨(R u63 Z3235 63),Z7649,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R (R Z4384 u26 26) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u86 (R u70 Z281 70) 86),(R (R Z4660 u106 106) u112 112),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6777 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7848 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z618,(R Z5070 u84 84),Z618,Z618⟩,⟨(R u40 Z1935 40),(R Z6155 u74 74),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7120 u74 74) u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3773⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2152,Z6438,Z2152,Z2152⟩,⟨Z3108,Z7387,Z3108,Z3108⟩,Z4046⟩,⟨⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z5713 u36 36) u100 100) u112 112),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2361,Z6618,Z2361,Z2361⟩,⟨(R u127 Z3257 127),Z7679,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21667 ok21667)
