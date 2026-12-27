import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s28872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 1116978477548601372) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 860288694903832612) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960491) (lf 6789149498030877360148) (lf 7449960491) (lf 7449960491))) (node (node (lf 1812045835) (lf 837769597188259894) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 837765193840148526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231057) (lf 1004410481391730744) (lf 5302231057) (lf 5302231057)) (node (lf 16577781975) (lf 8117450188125295378468) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 7600959357463881646096) (lf 3422773267) (lf 3422773267)) (node (lf 12953526455) (lf 1117002666804412488) (lf 12953526455) (lf 12953526455)) (node (lf 5973401685) (lf 81370839941128) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 7969876246530466807864) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 927851479636181016) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 122608700391432) (lf 565315) (lf 565315)) (node (lf 138553297944732) (lf 6936642381429482881036) (lf 138553297944732) (lf 138553297944732)) (lf 3244331))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 136351656640566) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813212455051) (lf 105014367158308) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 8117396136133673811988) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 1117004868713644108) (lf 13624369291) (lf 13624369291)) (node (lf 12550856883) (lf 9150485880549023481910) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 945863686705791044) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 6936777503711955402790) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 8855364976076177129488) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 981896874993287244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426767385) (lf 828755793682972680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 8117459208518689669180) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 1135020364117164056) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571875973) (lf 860278797688422412) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 738667311682322444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 136352327729216) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 972882534013272102) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181843694) (lf 7969939277134040809492) (lf 17181843694) (lf 17181843694))) (node (node (lf 112710479093893) (lf 981863889643962384) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685090965) (lf 7600959383852160712768) (lf 12685090965) (lf 12685090965)) (node (lf 48933972369477) (lf 1004421477716131914) (lf 48933972369477) (lf 48933972369477)) (node (lf 8658067517) (lf 7305739408983605051434) (lf 8658067517) (lf 8658067517))) (node (node (lf 14429642887) (lf 981870486713761816) (lf 14429642887) (lf 14429642887)) (node (lf 1423172670715281436) (lf 8855419053356566134862) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 12765696388194831515674) (lf 909828284765110280) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178765) (lf 990899677141106756) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 113260167282716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 1004423672578670604) (lf 127007486189767) (lf 127007486189767)) (node (lf 860261) (lf 7453313345080875483148) (lf 860261) (lf 860261)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 13825114190) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 105014769811498) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2072819) (lf 6936777502612443775012) (lf 2072819) (lf 2072819))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 9298239982621621616704) (lf 135801968418983) (lf 135801968418983)) (node (lf 12617969311018801217558) (lf 846753699786227720) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105591) (lf 909820590197129258) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 1116988373152940056) (lf 1946378251) (lf 1946378251)) (node (lf 516155) (lf 105012755791880) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 107759119400968) (lf 68725718605853) (lf 68725718605853)) (lf 3408159)) (node (node (lf 1564823) (lf 864776895999770652) (lf 1564823) (lf 1564823)) (node (lf 5973286983) (lf 891817739512496148) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 891789699013197836) (lf 16040911015) (lf 16040911015)) (lf 3424597)))) (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 303139) (lf 9298140883638609985564) (lf 303139) (lf 303139)) (node (lf 14497161414) (lf 882810541331480612) (lf 14497161414) (lf 14497161414)) (node (lf 16846250187) (lf 747678908983590932) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 1116994973108994106) (lf 5033287691) (lf 5033287691)) (node (lf 1581201) (lf 918829987132964910) (lf 1581201) (lf 1581201)) (node (lf 7583948817) (lf 1004421476508172344) (lf 7583948817) (lf 7583948817)) (node (lf 70926621024313) (lf 891802893152731172) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013707411) (lf 9150485859658302554128) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 9298122893429356281928) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901719) (lf 846766893925957640) (lf 8120901719) (lf 8120901719)) (node (lf 8658034753) (lf 8117459206319666413624) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537319477269) (lf 1117002666804314136) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 122609103093768) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 8117234002149041668108) (lf 1827031) (lf 1827031)) (lf 3506479))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 113262180548666) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 1004400584578973734) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 7453331363877431509012) (lf 16175194319) (lf 16175194319))) (node (node (lf 42333143965709) (lf 117653516222499) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308986035) (lf 927841584434233398) (lf 16308986035) (lf 16308986035)) (node (lf 63228026183699) (lf 107764958167108) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255135803) (lf 8117396146029278461990) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046451145187332) (lf 1080943082922999824) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 8855401037858544992332) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776150) (lf 909820588183601160) (lf 16644776150) (lf 16644776150)) (node (lf 3285391) (lf 945859282820808764) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 136347495596056) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412634141899923931268) (lf 1004400582834143244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 7305658327697637818380) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 1335320) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 13422461000) (lf 1400875) (lf 1400875)) (node (lf 630853) (lf 105014501376038) (lf 630853) (lf 630853)) (node (lf 8255332435) (lf 972858890352525332) (lf 8255332435) (lf 8255332435))) (node (node (lf 918820095555379338) (lf 7379400270195359711248) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1548453) (lf 9150485886046581620800) (lf 1548453) (lf 1548453)) (node (lf 46734814781461) (lf 1004421478253002834) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598973) (lf 828755796904312874) (lf 16980598973) (lf 16980598973))) (node (node (lf 48929945346069) (lf 12482723864) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557187741) (lf 981902372551442516) (lf 106115557187741) (lf 106115557187741)) (node (lf 120410684874907) (lf 101162049536008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 990902975675990090) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 131951865233436) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 860277698713649172) (lf 127008023109831) (lf 127008023109831)) (node (lf 827429) (lf 828739304229896204) (lf 827429) (lf 827429)) (lf 3342663))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 14362001492) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 1004411580500721714) (lf 1695823) (lf 1695823)) (node (lf 2072805) (lf 7969822192339821985828) (lf 2072805) (lf 2072805))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8043699260418551283784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 972854491231649800) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056439) (lf 846774593460338738) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 927841584031383576) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 105014366601224) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 108858631045128) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 8191210140627507527822) (lf 8855337961075482624028) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 945860935041040404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 8117540246923703418892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 58829040082955) (lf 909832139095752740) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584178253) (lf 7969795161945964691476) (lf 7584178253) (lf 7584178253))) (node (node (lf 80396297311661228071944203) (lf 1080969474624847936) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131954281660560) (lf 1080959575597416494) (lf 131954281660560) (lf 131954281660560)) (node (lf 925773) (lf 882810542942093372) (lf 925773) (lf 925773)) (node (lf 13872528070709319761976) (lf 945846088681275428) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12013756563) (lf 7896125277042280857616) (lf 12013756563) (lf 12013756563)) (node (lf 2039993) (lf 9298239987019668127816) (lf 2039993) (lf 2039993)) (node (lf 8120901717) (lf 972867685371379720) (lf 8120901717) (lf 8120901717)) (node (lf 17249050873) (lf 7969939296925250109496) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 963882476215304216) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 120959097602056) (lf 1613893) (lf 1613893)) (node (lf 1585337443753328672) (lf 6789140486433576091660) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3309875))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 136351925076026) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 882810541465698342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 7748515297854340235284) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 9663873040) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12416606357) (lf 1116992771199762486) (lf 12416606357) (lf 12416606357)) (node (lf 120410953375891) (lf 945864786217418822) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 846767996390572070) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 8855419019271705673744) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9150666036628746534988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 828760191729549320) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935))) (node (node (lf 121508719763613) (lf 1135026961187029016) (lf 121508719763613) (lf 121508719763613)) (node (lf 56630687948871) (lf 1004410478438940684) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 6789167508031340363788) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 1105927) (lf 105564055535640) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 136352864600136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241755205) (lf 1004406082405629994) (lf 6241755205) (lf 6241755205)) (node (lf 2056435) (lf 747687705076613156) (lf 2056435) (lf 2056435))) (node (node (lf 3154239499) (lf 8043483056850111528976) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 8855355995265201438784) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1004423677678944344) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224522429) (lf 7305793452179133595690) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 48929945329673) (lf 13825064984) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 1080983764853276756) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029609626) (lf 945859281344233480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326229)) (node (node (lf 1319055) (lf 783712102706954268) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 860280997248581652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369543845) (lf 846753702739410956) (lf 15369543845) (lf 15369543845)) (lf 3293515))) (node (node (node (lf 9739988966106397196292) (lf 13691543628) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 16912449620) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1004418177570586674) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7453331372673524531236) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 7084369458605781860368) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 927851480038883400) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 765693303332175880) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023663) (lf 7231970454783723536440) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 981886979388424216) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 105014769303560) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 51132995575837) (lf 972892974139195400) (lf 51132995575837) (lf 51132995575837)) (lf 3260709)) (node (node (lf 270365) (lf 8043699236229295472668) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 105013293416468) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040712) (lf 6936714443421567451156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 972882533879054372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1639371844128374860) (lf 7305739396888977145876) (lf 1639371844128374860) (lf 1639371844128374860))) (node (node (lf 13624254603) (lf 981894680869027912) (lf 13624254603) (lf 13624254603)) (node (lf 63225610002451) (lf 7379562420672666271798) (lf 63225610002451) (lf 63225610002451)) (node (lf 598033) (lf 891820491177246788) (lf 598033) (lf 598033)) (node (lf 17249018041) (lf 6936741474914936373286) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 8855365009061525962828) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865689) (lf 828753594659684360) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 7305793462074738245692) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 113255335444504) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 860268902083624972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 7453223273088327909388) (lf 876647) (lf 876647)) (lf 3178809))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 12282290311) (lf 113262583201856) (lf 12282290311) (lf 12282290311)) (node (lf 5167996997) (lf 909832139229970470) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 8117459186528457113620) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093899) (lf 918813493921251344) (lf 112710479093899) (lf 112710479093899)) (node (lf 1548467) (lf 7600977394952135344186) (lf 1548467) (lf 1548467)) (node (lf 1089988771729391762) (lf 1004423676470984774) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250171) (lf 990883184466690086) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 864776894657298456) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 1117005965339295822) (lf 35738222026781) (lf 35738222026781)) (node (lf 67626072694859) (lf 97863514603528) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260681) (lf 8117513256112264724548) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730829) (lf 102265050841116) (lf 121508719730829) (lf 121508719730829)) (node (lf 98530627489893313900199942) (lf 1004413776973873164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 801717706465624076) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 918823944650850332) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 117661435084876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 945860936517435434) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 7305676355290286866468) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 9150512907644345892928) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 122610311299164) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007735) (lf 7453376411968333201450) (lf 1007735) (lf 1007735))) (node (node (lf 84626873552489231146975240) (lf 16107044888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 8855419057754612645974) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 891820483057057800) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 1269903) (lf 9297996768450533867548) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 860288693830090772) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 882782499758440460) (lf 7047274535) (lf 7047274535)) (lf 3342673))) (node (node (node (lf 9740205143287027277830) (lf 14631067738) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 1004423675128807474) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130775) (lf 846766896878944292) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 7600923328666862616592) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937331224) (lf 9298086864632337252424) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798002144061571222) (lf 891794094777597960) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958079) (lf 8117414170323392626744) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 927847081589604376) (lf 12550627467) (lf 12550627467)) (node (lf 12953559225) (lf 122607894986760) (lf 12953559225) (lf 12953559225)) (node (lf 139103053766813) (lf 118754235842568) (lf 139103053766813) (lf 139103053766813)) (lf 3211559)) (node (node (lf 4362346513) (lf 8855364982673246896156) (lf 4362346513) (lf 4362346513)) (node (lf 5973286921) (lf 860280998322323492) (lf 5973286921) (lf 5973286921)) (node (lf 1925227) (lf 7748371182666264117268) (lf 1925227) (lf 1925227)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 1134992876326518812) (lf 12953329809) (lf 12953329809)) (node (lf 118760746303684) (lf 1004403882979688484) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 6936723450620822208532) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 963870386754863158) (lf 2885787659) (lf 2885787659)) (node (lf 1581231) (lf 9150422825756193669166) (lf 1581231) (lf 1581231)) (node (lf 647241) (lf 1004411580903374904) (lf 647241) (lf 647241)) (node (lf 16577781943) (lf 882795693897973796) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 900799095949033488) (lf 5570453523) (lf 5570453523)) (node (lf 1515703) (lf 1135017065582329928) (lf 1515703) (lf 1515703)) (node (lf 66526426882133) (lf 747687700647411720) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658067521) (lf 8117450199120411656248) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025429) (lf 109956800512024) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 108864469516296) (lf 581699) (lf 581699)) (node (lf 1135028616763637916) (lf 7231790286609372577804) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3309867))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 1315106069256880132) (lf 105565599039546) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314784459) (lf 122606553202724) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 828743702276407316) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 113255335444515) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 7600977392753112088630) (lf 12282388627) (lf 12282388627)) (node (lf 50033618231379) (lf 1004418178778546244) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332411) (lf 6936804525309719674918) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182981046451145187346) (lf 9150512881256066826256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 103916399648939) (lf 1080976068271833164) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 846770192460890120) (lf 136903762043081) (lf 136903762043081)) (node (lf 3219847) (lf 891816087292264508) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 117653516222488) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 1004393985764278284) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 6789149493632830849036) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 138551351017536) (lf 1515687) (lf 1515687)) (node (lf 6241755211) (lf 1004421475300212774) (lf 6241755211) (lf 6241755211)) (node (lf 1990771) (lf 8117513229723985657876) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 1080943082922508304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1548473) (lf 900825484228100160) (lf 1548473) (lf 1548473)) (node (lf 48933972369429) (lf 1004423676739420234) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389369917) (lf 7453313361573549899818) (lf 8389369917) (lf 8389369917))) (node (node (lf 14429905047) (lf 1080949679992307736) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656265465914) (lf 9298140911126400680014) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 121510733439179) (lf 945857082320945160) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 8117477228414757322822) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 10469670940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113812943986823) (lf 76972793782284) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 7748461250260765179916) (lf 7047258181) (lf 7047258181)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 122606955855914) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980582629) (lf 6936804524210208047140) (lf 16980582629) (lf 16980582629))) (node (node (lf 13892706439) (lf 9664364560) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 7600977402648716738632) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419557713788950) (lf 882782497342062600) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105583) (lf 972870984980430890) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 1135002771930857496) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 122604941836296) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 909835981346619400) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 1826967) (lf 7527172387765978988572) (lf 1826967) (lf 1826967)) (node (lf 7047028807) (lf 1004411578487455764) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 8117477196528920117260) (lf 16577781959) (lf 16577781959)) (lf 3408215)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 319523) (lf 9298275991627431346204) (lf 319523) (lf 319523)) (node (lf 14497161412) (lf 1004410480049553444) (lf 14497161412) (lf 14497161412)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 900825489529700416) (lf 2885902347) (lf 2885902347)) (node (lf 1974465) (lf 927837186387722286) (lf 1974465) (lf 1974465)) (node (lf 630857) (lf 1004423675531460664) (lf 630857) (lf 630857)) (node (lf 66527500640313) (lf 8117477209723059650596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 9298059812248247402512) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8855419050058031251528) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 882795691481792520) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 891813888269008952) (lf 1056881) (lf 1056881))) (node (node (lf 51129505521677) (lf 1135017065582231576) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630403) (lf 115461539381256) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 666609717644263436) (lf 1827023) (lf 1827023)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 12482936890) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 860288695038050342) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 7969840197942238478356) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 119852807913507) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133602945163411) (lf 8855364996966898057270) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438002440724053245970) (lf 122608700686404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599027) (lf 828753597881057318) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312403) (lf 1116971880478834704) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 9150548943038434689100) (lf 138001260044443) (lf 138001260044443)) (node (lf 136354006221000) (lf 972870983906312200) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293443) (lf 8117540273311982485564) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 138546787287064) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026930679425286276) (lf 1004403881369075724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 7969741114352389636108) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 1597464) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 117661166649416) (lf 32438747488267) (lf 32438747488267)) (node (lf 5167947789) (lf 122606687420454) (lf 5167947789) (lf 5167947789)) (node (lf 8255332403) (lf 990873288862040084) (lf 8255332403) (lf 8255332403))) (node (node (lf 918820095354028164) (lf 7600761199080276983824) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548437) (lf 9298059838636526469184) (lf 1548437) (lf 1548437)) (node (lf 51133264076869) (lf 1004423677276291154) (lf 51133264076869) (lf 51133264076869)) (node (lf 139105067049149) (lf 7231970447087142141994) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759301641) (lf 12885426200) (lf 31337759301641) (lf 31337759301641)) (node (lf 139101174472891) (lf 1080981565829988436) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675210) (lf 882808885621522440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 8117540285406610391122) (lf 3178773) (lf 3178773))) (node (node (lf 10551816850932691550222) (lf 136349911810076) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 118211393151111) (lf 1004392886789505044) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 7231970430594467725324) (lf 6778560549) (lf 6778560549)) (lf 3162443))) (node (node (node (lf 891803995751956615) (lf 12886237248) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142112669538808283150) (lf 14630469716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302214727) (lf 909832140035276850) (lf 5302214727) (lf 5302214727)) (node (lf 138555110080740) (lf 828752498369429540) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1140973577) (lf 136349106503696) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651826838) (lf 8855355999663247949896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 990868890009567240) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056431) (lf 882803390479368242) (lf 2056431) (lf 2056431))) (node (node (lf 85232590957988797898440714) (lf 100061195714584) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564855) (lf 122606552645640) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 972888576092618760) (lf 6241755165) (lf 6241755165)) (lf 3178789)) (node (node (lf 2214830105) (lf 9298059818845317169180) (lf 2214830105) (lf 2214830105)) (node (lf 5973286981) (lf 1004418175557320724) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 972854492306014220) (lf 66528037642313) (lf 66528037642313)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 102266795671606) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 1004413778584485924) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533773) (lf 801722104512135188) (lf 8389533773) (lf 8389533773))) (node (node (lf 9597722763) (lf 1116998271643877440) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1116988373153251374) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 1004421476776607804) (lf 630801) (lf 630801)) (node (lf 16712130777) (lf 972867686445547556) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161240211) (lf 8043699229632225706000) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 9298276015816687157320) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 990882084149297160) (lf 5973385241) (lf 5973385241)) (node (lf 17249050865) (lf 945857083797553208) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 981896874993221656) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943860034904130) (lf 122610311200776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 6936714439023520940044) (lf 843877) (lf 843877)) (lf 3326259))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 138550948364346) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 1004410480183771174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 7969876226739257507860) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474236461060) (lf 819734300642705424) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1515699) (lf 1135007169977679926) (lf 1515699) (lf 1515699)) (node (lf 133605092909203) (lf 1004418178912763974) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 882796793409601574) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 9298140877041540218896) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 963883575726997582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 846774590507466760) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 891820485338775620) (lf 3178761) (lf 3178761))) (node (node (lf 103914386137229) (lf 1117024657037197336) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834057990151) (lf 891817738975625228) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 7305676342096147333132) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 138551887888456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5167947789) (lf 882810541734133802) (lf 5167947789) (lf 5167947789)) (node (lf 1990867) (lf 6789167521225479897124) (lf 1990867) (lf 1990867))) (node (node (lf 5301723147) (lf 8855139796094808195088) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 9150503900445091135552) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200349672429731908) (lf 118760074444888) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980353213) (lf 7453367404769078444074) (lf 16980353213) (lf 16980353213))) (node (node (lf 48932092846101) (lf 688152) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 1117012562409111636) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956382669815962) (lf 972880879511109640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 1564833) (lf 7084369465202851627036) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 1004396185324437524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7453367388276404027404) (lf 1892455) (lf 1892455)) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 13825761358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452175) (lf 131955757547606) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 972882534818578482) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 7748479277853414228004) (lf 7986896951) (lf 7986896951))) (node (node (lf 10805715085) (lf 819734302656217104) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 7896134315027861192776) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 828743699054886920) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 7305757431078695960632) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 1135009369000722456) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 105015306240008) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556701) (lf 990907372917112840) (lf 68725718556701) (lf 68725718556701)) (lf 3309861)) (node (node (lf 2214797329) (lf 8855355975473992138780) (lf 2214797329) (lf 2214797329)) (node (lf 48933166948361) (lf 122605479460884) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004680) (lf 7231862348601457147924) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 160531180961796) (lf 113261912113206) (lf 160531180961796) (lf 160531180961796)) (node (lf 99740291233316286277107722) (lf 1004421475165995044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1639378441600843852) (lf 7453313349478921994260) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 11476787339) (lf 1135017068199903304) (lf 11476787339) (lf 11476787339)) (node (lf 11289668611578869858322) (lf 7527136373262611120182) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7583899665) (lf 1004411581708681284) (lf 7583899665) (lf 7583899665)) (node (lf 16711884985) (lf 7231889380094826070054) (lf 16711884985) (lf 16711884985))) (node (node (lf 46730922074131) (lf 927820693713305616) (lf 46730922074131) (lf 46730922074131)) (node (lf 67624059232299) (lf 9150512914241415659596) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 846767993437601800) (lf 8120901705) (lf 8120901705)) (node (lf 17248952513) (lf 7969876248729490063420) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 963883575726948376) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115943859833552900) (lf 1004384090159480844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 7748371178268217606156) (lf 942183) (lf 942183)) (lf 3211577))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 12885590080) (lf 15503646887) (lf 15503646887)) (node (lf 630859) (lf 1004413778718703654) (lf 630859) (lf 630859)) (node (lf 925807) (lf 891794097059708948) (lf 925807) (lf 925807))) (node (node (lf 86321394720901) (lf 927820693310210064) (lf 86321394720901) (lf 86321394720901)) (node (lf 12013838485) (lf 1116994970223018042) (lf 12013838485) (lf 12013838485)) (node (lf 1089990970752647314) (lf 108864469794886) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 6936777505910978658346) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 900805692213133336) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1135020364117213262) (lf 68723839311931) (lf 68723839311931)) (node (lf 50033349713947) (lf 846777889042399240) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 945863680867319876) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 105563585773596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1004418175020449804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 6936804511016068513804) (lf 1990819) (lf 1990819)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 963859940924637212) (lf 4764852231) (lf 4764852231)) (node (lf 1053944579064422562) (lf 131955086458956) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 972882534281707562) (lf 121509793849485) (lf 121509793849485)) (node (lf 16309182643) (lf 7453250307880231714852) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 105562780467216) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 981890277923520576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587159) (lf 666609712007053320) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007727) (lf 8117459198623085019178) (lf 1007727) (lf 1007727))) (node (node (lf 84628054144109948558278664) (lf 16643981336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1135012671898730652) (lf 9298276025712291807322) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8389369947) (lf 909834881834975240) (lf 8389369947) (lf 8389369947)) (lf 3490077)) (node (node (lf 1564827) (lf 7379562406379015110684) (lf 1564827) (lf 1564827)) (node (lf 4899528773) (lf 1004406080929234964) (lf 4899528773) (lf 4899528773)) (node (lf 7449927751) (lf 7453376395475658784780) (lf 7449927751) (lf 7449927751)) (lf 3162451))) (node (node (node (lf 9740205143287027277828) (lf 16107462768) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998050958) (lf 105015306682418) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130743) (lf 7453367401470543560740) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 864770298930003984) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732695606) (lf 963880277192114248) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9076798002144061472918) (lf 909808493555515400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445859000902036996286) (lf 846777891995222072) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111115) (lf 981890277923356696) (lf 14698111115) (lf 14698111115)) (node (lf 12953559201) (lf 105015977410568) (lf 12953559201) (lf 12953559201)) (node (lf 139103053652125) (lf 120953259130888) (lf 139103053652125) (lf 139103053652125)) (lf 3260711)) (node (node (lf 270353) (lf 963856087936303132) (lf 270353) (lf 270353)) (node (lf 7047028745) (lf 1004396186398179364) (lf 7047028745) (lf 7047028745)) (node (lf 909419) (lf 7969732111551181389844) (lf 909419) (lf 909419)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 105563922071696) (lf 8855419025868775440412) (lf 105563922071696) (lf 105563922071696)) (node (lf 13490503876) (lf 860290893927120932) (lf 13490503876) (lf 13490503876)) (node (lf 16040943819) (lf 7231871355800711905300) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 864793393975787578) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 864786791604420654) (lf 1433745) (lf 1433745)) (node (lf 925775) (lf 1004418177973239864) (lf 925775) (lf 925775)) (node (lf 16577650871) (lf 7453376408669798318116) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 8043681215233716191248) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855401035659521736776) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603545) (lf 765702099425329160) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658034801) (lf 882806689014251576) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025421) (lf 963880277192015896) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 122608834625544) (lf 614467) (lf 614467)) (node (lf 138553297830044) (lf 7305577262904345001996) (lf 138553297830044) (lf 138553297830044)) (lf 3359023))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 1351813) (lf 109963645616186) (lf 1351813) (lf 1351813)) (node (lf 120410282221707) (lf 860280998456541222) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 7231970434992514236436) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 1080977167783411747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 8855355989767643299894) (lf 16308953267) (lf 16308953267)) (node (lf 63227757764691) (lf 1004421477313478724) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255266907) (lf 7231952430489609371686) (lf 8255266907) (lf 8255266907))) (node (node (lf 10182981044251920580612) (lf 9298086833846011674640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399583387) (lf 1117004865827668044) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006221000) (lf 882798990016725000) (lf 136354006221000) (lf 136354006221000)) (node (lf 3227907) (lf 8117477222917199183932) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730843) (lf 119852807913496) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026932878649893058) (lf 860280996711710732) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 6936723446222775697420) (lf 1925349) (lf 1925349)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 927831143100301328) (lf 10000375941) (lf 10000375941)) (node (lf 1515685) (lf 112163608428616) (lf 1515685) (lf 1515685)) (node (lf 5167996941) (lf 990896932522786854) (lf 5167996941) (lf 5167996941)) (node (lf 7986896979) (lf 945837292588253204) (lf 7986896979) (lf 7986896979))) (node (node (lf 7526974222789667537028) (lf 1116971880478343184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515685) (lf 8043681241621995257920) (lf 1515685) (lf 1515685)) (node (lf 51132995625029) (lf 111063493050442) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227422780) (lf 7969822195638356869162) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 963870385950048390) (lf 1134992876326060056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1423205656064114716) (lf 9150666037728258162766) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 138003542139083) (lf 972878680487821320) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 972886378143219782) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615890572) (lf 117658213859356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023060679) (lf 105012756545548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 7969822179145682452492) (lf 7047258149) (lf 7047258149)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 136353267253326) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960038027404) (lf 882810542271004722) (lf 120960038027404) (lf 120960038027404)) (node (lf 2072825) (lf 7231952429390097743908) (lf 2072825) (lf 2072825))) (node (node (lf 13892968591) (lf 117657408552976) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 918844280784126024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713690646) (lf 891789696731021320) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2105567) (lf 990885383489945642) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 900819985864507416) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 105013292728328) (lf 516143) (lf 516143)) (node (lf 8389369941) (lf 972886377069330440) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 1564815) (lf 7600959364060951412764) (lf 1564815) (lf 1564815)) (node (lf 4899528713) (lf 909832138022010900) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 909804097522712588) (lf 16577781927) (lf 16577781927)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 352291) (lf 102266258800686) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 891817740586237988) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 7969759133148945661972) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 105564055699520) (lf 5033385995) (lf 5033385995)) (node (lf 1974417) (lf 963865983540953134) (lf 1974417) (lf 1974417)) (node (lf 7583932489) (lf 105015709335608) (lf 7583932489) (lf 7583932489)) (node (lf 13872528070710259286072) (lf 909817291662245924) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 7600977371862391160848) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 9298140907827865796680) (lf 1581241) (lf 1581241)) (node (lf 66526426882073) (lf 891802890870751240) (lf 66526426882073) (lf 66526426882073)) (node (lf 8657969217) (lf 7969903268128231079992) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 927853678659469336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 122609640030216) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 6272631652368769122316) (lf 761945) (lf 761945)) (lf 3227955))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 119859250413626) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456770) (lf 1004403883113906214) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 8117414150532183326740) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797105876965343236) (lf 1080983768276009050) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 9150512902146787754038) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 909835989198389318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599019) (lf 7969840207837843128358) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 1134986279256752144) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 8855419052257054507084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136354006221000) (lf 990885382684229640) (lf 136354006221000) (lf 136354006221000)) (node (lf 3318163) (lf 972880880585080892) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 1080981565829988376) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026932878448541828) (lf 860290892316508172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 8117315066942334484492) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 100066497314840) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (node (lf 761933) (lf 860285396771553322) (lf 761933) (lf 761933)) (node (lf 7718199347) (lf 6936723459416915230756) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 702640712344371216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351829) (lf 7600977398250670227520) (lf 1351829) (lf 1351829)) (node (lf 51133264076821) (lf 115461539561554) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249050845) (lf 8117414162626811232298) (lf 17249050845) (lf 17249050845))) (node (node (lf 18143619751945) (lf 13422362648) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 1117010363385823316) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 891816085010481160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 990907373722501202) (lf 3277077) (lf 3277077))) (node (node (lf 1319067) (lf 138548935098396) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 860278798225293332) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876165) (lf 7969840193544191967244) (lf 1876165) (lf 1876165)) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 13423108168) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 16107044948) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449731147) (lf 1004413779524010034) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7231970443788607258660) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 138548129792016) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9150503904843137646664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 76972793364488) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056415) (lf 909824988243640370) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 1080963973643681816) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 105014500835336) (lf 1564847) (lf 1564847)) (node (lf 8389369885) (lf 990902974870536200) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 2214830097) (lf 7600977378459460927516) (lf 2214830097) (lf 2214830097)) (node (lf 7047028805) (lf 990896931314827284) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 990868890815528972) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 58829979607051) (lf 945860936114782244) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594113032268) (lf 6936804515414115024916) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 10403029131) (lf 918844286085726280) (lf 10403029131) (lf 10403029131)) (node (lf 32439284424723) (lf 1135002771931168814) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932433) (lf 105015977771068) (lf 7583932433) (lf 7583932433)) (node (lf 16712130745) (lf 990882084955062308) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 8855355968876922372112) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 927853679062138956) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 90166933094408) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249050817) (lf 8117540271112959230008) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127537679366701088780) (lf 1080976068271767576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926090784102505085681668) (lf 12818645000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 7231862344203410636812) (lf 876645) (lf 876645)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 11745419399) (lf 109964048269376) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478159274122) (lf 891817740720455718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 8117450179329202356244) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 864770297587499024) (lf 86321394720907) (lf 86321394720907)) (node (lf 12685041829) (lf 7527136375461634375738) (lf 12685041829) (lf 12685041829)) (node (lf 1089990970954113218) (lf 972886383981690950) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 7969885243834116915238) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 9150666003643397701648) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 981897974504915022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978131) (lf 882803388063301640) (lf 67626206978131) (lf 67626206978131)) (node (lf 3211529) (lf 8117477227315245695044) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 1135039055815114776) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 1004411577950584844) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925315) (lf 765688909446594572) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 113263388508236) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241755149) (lf 1004410480452206634) (lf 6241755149) (lf 6241755149)) (node (lf 1990835) (lf 6936741473815424745508) (lf 1990835) (lf 1990835))) (node (node (lf 3154239495) (lf 95667175669776) (lf 3154239495) (lf 3154239495)) (node (lf 31339772698647) (lf 927847081992372288) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200349672429617172) (lf 122610042863704) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153060609606779068) (lf 7969876238833885413418) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 31338296188937) (lf 14362001432) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980123837) (lf 1135026961187029076) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 990895278289027080) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 1826977) (lf 819740899725983772) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 860285395295158292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 7969876222341210996748) (lf 7449944167) (lf 7449944167)) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 1335380) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 131956025983066) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 1004421476105519154) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 7969840206738331500580) (lf 7986667575) (lf 7986667575))) (node (node (lf 87970662170764) (lf 9150404794865009737744) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136281) (lf 8855365006862502707272) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 846758097832804360) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 7453331383668640809016) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 900825483422728216) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 122607492284424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053766861) (lf 115455700910088) (lf 139103053766861) (lf 139103053766861)) (lf 3326245)) (node (node (lf 4362346521) (lf 9298077833243826683932) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 860278799299035172) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 7305649324896429572116) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 160535408844834) (lf 12214501430) (lf 160535408844834) (lf 160535408844834)) (node (lf 120410416455883) (lf 990896932388569124) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441198141516) (lf 7748461254658811691028) (lf 1639378441198141516) (lf 1639378441198141516))) (node (node (lf 13624270987) (lf 112161125466188) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 7600923349557583544374) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 925713) (lf 909834889686761540) (lf 925713) (lf 925713)) (node (lf 1153058410315055288) (lf 7969759143044550311974) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46731190509587) (lf 7896134284241535614992) (lf 46731190509587) (lf 46731190509587)) (node (lf 67623924949035) (lf 9298086866831360507980) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 91266444738568) (lf 5973286937) (lf 5973286937)) (node (lf 1157563659344281792) (lf 8117450201319434911804) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 103914386186389) (lf 1080977167783411736) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840344261) (lf 860277698176778252) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 7969732107153134878732) (lf 942187) (lf 942187)) (lf 3277113))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 119859653066816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996941) (lf 945860936248999974) (lf 5167996941) (lf 5167996941)) (node (lf 925801) (lf 7969903248337021779988) (lf 925801) (lf 925801))) (node (node (lf 112709673787525) (lf 79170474541072) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466533) (lf 9298140900131284402234) (lf 1466533) (lf 1466533)) (node (lf 8929206034056095482002) (lf 122608834904134) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 6936804527508742930474) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 927827290380009496) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 8043744299713359953998) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388745191374874) (lf 882806686598234120) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326217) (lf 8117540277710028996676) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 109961632350236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 972882532268441612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 7231952416195958210572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 1080953531236483100) (lf 4764917767) (lf 4764917767)) (node (lf 1053937981793255562) (lf 136353133035596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793800333) (lf 990896932791222314) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980582643) (lf 7969759141945038684196) (lf 16980582643) (lf 16980582643))) (node (node (lf 9731956871) (lf 109960827043856) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1116998268757901376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 738667307118723080) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889000144529899582) (lf 891806191687614506) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 84628054252200188107210772) (lf 16912449560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 122610042732607) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 972885277557686280) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 1826971) (lf 7527136358968959959068) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 882810540257738772) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7969885229540465754124) (lf 6912794663) (lf 6912794663)) (lf 3277139))) (node (node (node (lf 1138699) (lf 16644333688) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 138555109113976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998018190) (lf 122607492726834) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 7748515306650433257508) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262908952) (lf 981894675970031688) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9076798001593970114710) (lf 972858889278226440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067577) (lf 7453367412465659838520) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 1080969471201902616) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 122608163454984) (lf 17248559293) (lf 17248559293)) (node (lf 138553297944780) (lf 6051198665889813790732) (lf 138553297944780) (lf 138553297944780)) (lf 3309863)) (node (node (lf 532513) (lf 981870486714220572) (lf 532513) (lf 532513)) (node (lf 57730333745161) (lf 860285396368900132) (lf 57730333745161) (lf 57730333745161)) (node (lf 876619) (lf 8117306064141126238228) (lf 876619) (lf 876619)) (lf 3162467))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 1004406082002976804) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 8117315071340380995604) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 963872585778118714) (lf 2885804043) (lf 2885804043)) (node (lf 1974447) (lf 900815588623450158) (lf 1974447) (lf 1974447)) (node (lf 647185) (lf 972882535221231672) (lf 647185) (lf 647185)) (node (lf 2039929) (lf 8117459195324550135844) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 8855337954478412857360) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 9150548940839411433544) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 828752495148040200) (lf 5973401673) (lf 5973401673)) (node (lf 1056889) (lf 7969885253729721565240) (lf 1056889) (lf 1056889))) (node (node (lf 18143888187405) (lf 1080973869248479256) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 111063492804616) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 7969660049559096819724) (lf 1827035) (lf 1827035)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 1876133) (lf 112162668904506) (lf 1876133) (lf 1876133)) (node (lf 129207314800843) (lf 860285396503117862) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 7305757411287486660628) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9150503894947532996662) (lf 12550824083) (lf 12550824083)) (node (lf 63228026216531) (lf 1004423676336767044) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255266875) (lf 7969822193439333613606) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981046450943836164) (lf 981863889644453904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 1135019264605585484) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564376776) (lf 891806189405683720) (lf 14564376776) (lf 14564376776)) (node (lf 3252619) (lf 909830485801779260) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 131948912214040) (lf 88521223348365) (lf 88521223348365)) (node (lf 918844288368394372) (lf 860285394758287372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 7231871351402665394188) (lf 1990885) (lf 1990885)) (lf 3277117))) (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 12349391012) (lf 113263120072776) (lf 12349391012) (lf 12349391012)) (node (lf 6241755205) (lf 1004423674323501094) (lf 6241755205) (lf 6241755205)) (node (lf 7986896947) (lf 8117540251321749930004) (lf 7986896947) (lf 7986896947))) (node (node (lf 918813498284261508) (lf 85771570872336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515669) (lf 8855337980866691924032) (lf 1515669) (lf 1515669)) (node (lf 51132995624981) (lf 122609103339594) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599005) (lf 8117396148228301717546) (lf 16980599005) (lf 16980599005))) (node (node (lf 13745439023113) (lf 12214255640) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 9298239990318203011150) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 990893079265738760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 972888577166475338) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 119857237147676) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 122604942589964) (lf 118210990497927) (lf 118210990497927)) (node (lf 827461) (lf 8117396131735627300876) (lf 827461) (lf 827461)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 138552290541646) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960037978252) (lf 891817741525762098) (lf 120960037978252) (lf 120960037978252)) (node (lf 2040037) (lf 7748461263454904713252) (lf 2040037) (lf 2040037))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 7896125307828606435400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 945832893064773640) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105535) (lf 6936804531906789441586) (lf 2105535) (lf 2105535))) (node (node (lf 6107127819) (lf 918834384642424856) (lf 6107127819) (lf 6107127819)) (node (lf 1581247) (lf 122605478772744) (lf 1581247) (lf 1581247)) (node (lf 6241820701) (lf 990900775847247880) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 1826959) (lf 900805693018800156) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 1004413777510744084) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 945832894541742092) (lf 15503777959) (lf 15503777959)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 105564793733166) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 1004411579561197604) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 765693307493105684) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033517067) (lf 981890282822516800) (lf 5033517067) (lf 5033517067)) (node (lf 16174817425) (lf 981880382318870574) (lf 16174817425) (lf 16174817425)) (node (lf 5167980561) (lf 122607895380024) (lf 5167980561) (lf 5167980561)) (node (lf 13872496543862660726840) (lf 8117513238520078680100) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14161207443) (lf 918813494458548240) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 9150666034429723279432) (lf 16711688377) (lf 16711688377)) (node (lf 5973385289) (lf 909817289648668680) (lf 5973385289) (lf 5973385289)) (node (lf 1056833) (lf 8117477220718175928376) (lf 1056833) (lf 1056833))) (node (node (lf 51129237020685) (lf 112155823800344) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 122610042732552) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 6567779557548658819084) (lf 1056861) (lf 1056861)) (lf 3277107))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 131953878499386) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 860290894061338662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 846758100785922068) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474236461066) (lf 702640708586242064) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12685090995) (lf 981884780365381686) (lf 12685090995) (lf 12685090995)) (node (lf 133605361377491) (lf 1004413780866187334) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 8117414160427787976742) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 8855401004873196158992) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 9298140910026889052236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16644776136) (lf 93465468026888) (lf 16644776136) (lf 16644776136)) (node (lf 3326211) (lf 990895279094595644) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 1117010363385823256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 747674510937079820) (lf 1892547) (lf 1892547)) (lf 3440961))) (node (node (node (lf 882795696851353733) (lf 102265520603160) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10994520702000933650442) (lf 131954818023496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 630797) (lf 860290894329774122) (lf 630797) (lf 630797)) (node (lf 2023667) (lf 7305658340891777351716) (lf 2023667) (lf 2023667))) (node (node (lf 3154255887) (lf 7895909104260166680592) (lf 3154255887) (lf 3154255887)) (node (lf 846777896962130068) (lf 918839882737614912) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 48933972254741) (lf 122609640210514) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249050813) (lf 846770195413827626) (lf 17249050813) (lf 17249050813))) (node (node (lf 31337759285257) (lf 13690830872) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 1135024762163740756) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 909830483788398600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 990910672257384536) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 7084333436405832597532) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 1004393986301149204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876133) (lf 8117414146134136815628) (lf 1876133) (lf 1876133)) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 13423370312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 16643981396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302214671) (lf 945860937054306354) (lf 5302214671) (lf 5302214671)) (node (lf 8121147479) (lf 7305757420083579682852) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 783705505637187600) (lf 2214731785) (lf 2214731785)) (node (lf 1515577) (lf 9298077857433082495048) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 738671705165299720) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 990889781536456754) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 864793387331960856) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 122606686879752) (lf 1581121) (lf 1581121)) (node (lf 68725718556749) (lf 111057654333448) (lf 68725718556749) (lf 68725718556749)) (lf 3227941)) (node (node (lf 4362346525) (lf 918820091528314908) (lf 4362346525) (lf 4362346525)) (node (lf 4899512329) (lf 1004423673115541524) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860044900) (lf 6789140490831622602772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 1004418176631062564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1639378441600843876) (lf 7231952420594004721684) (lf 1639378441600843876) (lf 1639378441600843876))) (node (node (lf 11476770955) (lf 109962102210632) (lf 11476770955) (lf 11476770955)) (node (lf 63225878470707) (lf 837769591886659638) (lf 63225878470707) (lf 63225878470707)) (node (lf 925769) (lf 122608163815484) (lf 925769) (lf 925769)) (node (lf 17249018073) (lf 6789167522324991524902) (lf 17249018073) (lf 17249018073))) (node (node (lf 7748434236364146507923) (lf 9150503874056812068880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 7896134317226884448332) (lf 33539064487979) (lf 33539064487979)) (node (lf 48933972287513) (lf 765703198936973320) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018097) (lf 972878681561825336) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 1117004865827602456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 14966128648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 7305649320498383061004) (lf 942181) (lf 942181)) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 112163071557696) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1004411579695415334) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 882786897804951572) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787531) (lf 900799095143333904) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685041813) (lf 864793388674187322) (lf 12685041813) (lf 12685041813)) (node (lf 981902380672499858) (lf 1004421477447696454) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 909818391173873702) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 10469212184) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 1080977167783460942) (lf 1548349) (lf 1548349)) (node (lf 51133398278171) (lf 909824986230177800) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227913) (lf 909834883848290372) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730837) (lf 100066027552796) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768226848834) (lf 909832137485139980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 6936777489418304241676) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 900809546141335580) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 13690896460) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793849541) (lf 909832139498405930) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 7231889378995314442276) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 100065222246416) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 8855365002464456196160) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 120959097700444) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 882798992432857130) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 14630469656) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472861) (lf 1117024657037197396) (lf 139101174472861) (lf 139101174472861)) (node (lf 6241869909) (lf 103361072824328) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 1269911) (lf 8043600157037493141532) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 1004400583371014164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 14362632278) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 138553095848026) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 990896933328093234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 8117414159328276348964) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 7527136352371890192400) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 9150512912042392404040) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061571270) (lf 882786895388639240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1958111) (lf 7969840217733447778360) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 918839882200645656) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 105015708942344) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 121510733389981) (lf 990910671452045320) (lf 121510733389981) (lf 121510733389981)) (lf 3162407)) (node (node (lf 270361) (lf 927827290783072284) (lf 270361) (lf 270361)) (node (lf 7047159881) (lf 1004393987374891044) (lf 7047159881) (lf 7047159881)) (node (lf 13282196226605860028488) (lf 7453223277486374420500) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1315106069256880132) (lf 131953610063926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129206509478091) (lf 1004423674189283364) (lf 129206509478091) (lf 129206509478091)) (node (lf 1639378441600794700) (lf 7969822183543728963604) (lf 1639378441600794700) (lf 1639378441600794700))) (node (node (lf 11476885643) (lf 1080976071694614604) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357025861650) (lf 864791189650931766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12396716463577138528272) (lf 1004413780731969604) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8389615707) (lf 765703203097755686) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 8043708236831480463376) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 963882476215369804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 801734195516096520) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 882808888037507132) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 1117005965339246616) (lf 121506572230805) (lf 121506572230805)) (node (lf 112713432342661) (lf 1004392886252634124) (lf 112713432342661) (lf 112713432342661)) (node (lf 876579) (lf 8117306059743079727116) (lf 876579) (lf 876579)) (lf 3326265))) (node (node (node (lf 2483200005) (lf 1335363) (lf 2483200005) (lf 2483200005)) (node (lf 1368229) (lf 131954281152576) (lf 1368229) (lf 1368229)) (node (lf 5167996997) (lf 1004418176765280294) (lf 5167996997) (lf 5167996997)) (node (lf 1056881) (lf 909808495569223700) (lf 1056881) (lf 1056881))) (node (node (lf 112710479126669) (lf 963849490866044944) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466517) (lf 7527172407557188288576) (lf 1466517) (lf 1466517)) (node (lf 51133264076883) (lf 1004418179181199434) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615677) (lf 7231952432688632627242) (lf 8389615677) (lf 8389615677))) (node (node (lf 12282159239) (lf 85767544340504) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 8855401038958056620110) (lf 68723839311901) (lf 68723839311901)) (node (lf 12765696388745191309338) (lf 891813885987192840) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3457291) (lf 972885278631592004) (lf 3457291) (lf 3457291))) (node (node (lf 8117414157133615939732) (lf 112160655638556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 1004421473555382284) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 1116982328255512604) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 138552156323916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 1004423674591936554) (lf 120960038027460) (lf 120960038027460)) (node (lf 2040051) (lf 765702103586127908) (lf 2040051) (lf 2040051))) (node (node (lf 13892722831) (lf 112159850332176) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 9150666030031676768320) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788998) (lf 828739301008310280) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105595) (lf 7969903260431649685546) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 95663149137944) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 14966128703) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 990899676335603720) (lf 51133398294557) (lf 51133398294557)) (lf 3359007)) (node (node (lf 1237135) (lf 7600923335263932383260) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 1004410478975811604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8117459182130410602508) (lf 16040911047) (lf 16040911047)) (lf 3391829))) (node (node (node (lf 1006739467) (lf 16912769148) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 819750795330633774) (lf 131403384971407) (lf 131403384971407)) (node (lf 647245) (lf 882810542673657912) (lf 647245) (lf 647245)) (node (lf 16577880247) (lf 7969876235535350530084) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 7527172381168909221904) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058732695576) (lf 1080973869248577608) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1777753) (lf 990873288056143880) (lf 1777753) (lf 1777753)) (node (lf 8658067569) (lf 7748515317645549535288) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 918844280247222296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9445602264933595545760) (lf 107764957872136) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 121510666272924) (lf 6789068428839538032652) (lf 121510666272924) (lf 121510666272924)) (lf 3162411)) (node (node (lf 10805813393) (lf 1080949679992766492) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125765) (lf 1004400584444756004) (lf 119310502125765) (lf 119310502125765)) (node (lf 876587) (lf 738671709728833556) (lf 876587) (lf 876587)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p28872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85412c425d842a097212dc21504b53d461c68f508a97161c2a543a587120e9221ac38d086910be1c6842e885b0e3421644798b1611e223bc58b08ed11f62c5847c85cf0dac17342eb86d60baa176c36b05d912d61c784b4866b0da419a432f86d20cba196c369065908f6109823c84bf085412f4f6381363d8a25ec38f097912de1c784b687ab0e2c1ea44fd8b1213f227dc58909f513e62c484f885cb0dac17242e986d60ba2156c2170559098610a826087af0e2c1eb43d387160f4a1e7c38b079d0f461c583d088630e342184433871a10ca25dc38f097513de2c484f686ff0d9c1bf50458c523d922a9c5870aa5153e2c3854e8a9b161c2a645518b0e154281dc38b207540561c79014a01308548044f8f8b123e3a3e5c36b0f95410e0258f6ea08305743fa875390461d4a3b0c76103951e564118794a07f01840f4503d84e6026c12e503b80d2179c1eb46ab842e1ac435582ac87330e041cc50398e1e16427e7c4911f9d40de53c848514c940c638785130ace047c8128fc9206140d6814864089730e3c25c50338ace4072818c1ef067240be0b18196a05b1c1c2888567204a07c43fd81970ebb1ed43ae501d83fa4072815c1690d523a06251853c9cfb1ac41974df99bf239f46f984c71d013846288811f1c2238ac18b8e0ca053189c31285bca04f1fd4410c823104140960f885670b21408e6ab8ced031a3402810d021204606440c98cdaa04733fc0c68ceaa04333d4670818f1aa93fc61c08041024a3fc41cc44b98cb612e2518ca311395407e2c48681078a13ea25cc1150971407638785911f7e0dd2518ca41067228c2703c0450c3d36b67038dad031a3aba7c8c0491f210cc61b48330875b115c1d6501b809a0eb280cc10b0975405e2c48528a02b161c2c484b48bcb17942f086fa853b083c14e4add94022aec19c8adc9d1f0e3c08584b89ae71ac41984d719ae235cc2618d769ae313342638d709bf33a3c6fc84c51bf93a3e26884c91d1d404e38a837ea0230e3c25c500f8bae01642f98077201b202c39dc7ef0e750cce1b48332a0170da43588332a0131834051825ea00f170c2f9462f8c6618bc2de439587020e52802c20d01060952801d0031e7e0fa4798500387ea0f7c7a24fff9ffe055c0a88d7e9fff37140a78d869ffb3ff47ff843f1bad40061fa85c307313ffe2218ffd9bc611446e94ffb9a42382c0a88ec49ff31ba436f869c9ee70e143018f731fe93fde01e8ff29feb083404782549fe7171c1cd477f88a6171c2ff8381041a020c01e82550efe0e6a3dfc7ef0f7d1d3e3f7874e9fe31f043a8c7a90ea13fbe28885909fdb1c5436a4feb8c420d94067826c86e71c0c1b94fe9872e184c2f84fe7870211242e383969fcb00d410f4fe381063eb27f0c5c90bfe0834041822304a63b4c3b54fdf8716162c2c483d69fbb055c0a88e168f1720a43c54fdb81be03d27ecc11509790b6e1b182da9faf1cd43dc4fbd86be3ef27eac037072d0aae0168f6905560ba27e9c099085d3f462c48f6b005a05b40f44fcf893a12144864fcd8f561e1641a87849f97074c0f280f49f931fcc3acc82f0eb13f1e35686ab0b79033630286368193032400980cc9f8b02642184fc38d5e15e436a447b8b16039423d4fc1813210ca7dfc7b10fef1fe43fb4fbd83fa0dda7ddc0451eea00b20e2c58706d21aec37d41c3838607340e242218b8a08827dcc5dd00be0ef27dbc21f1f6b01d47d9c76d0e6b20ac39a4fb1843e16547d7c8130edd1c9e3b787270e8a3eb6018844f1f5703b40564223841200ec1114fa98bfa18627d3c5ff0c313e96061819b034e07a27d1c3971f4318747cfc7bb102720744094f9b8c7a17c27cccf9b1f3d1dfe7cc877e9f3f173c73485cd1e02010c10485bf04411cb63df872d1f3b1dcc10f4f9b8ee61cb43df85cf1cd217347808043070216fc7cd8449072d3e6e2e68f959f2a3c023e5c68502860ba2390c7cb0e421dac10f4f9990521eda7cbc63d0c313e561f68f169f271f2c414876a9f2311741d64f8f8d0a050c27c475f83e2072c2c8875f106a1fc27c6c7710e9b20643a64f8b8a7e072c3f4882f0ec10ea602483a89f13063c22a80b29f0b1d543fc88248c3f025c06140078876001a30dc38d1f09165630f85950c353e1e2fe84430c393e1630680a308613e0e1628e149f0316642f84f79812e09c412e4f75820e04140f447779ef21dda23dc63508f50e9e1c483a6800f001c0018f749eff162c23d4f719ee21dfa7bec8290f953dee1c483ac8f871c843e14f79905220127b7c3891edd396e2ff85fd1cb53b4e414877e8f3f1f143e647318e621e7a3eec5ff0bfa3b4a394c7290fb93dde0038001100f175c1dd47238e46201a3c7c7290f1d1f1639187c49eeb17f420c43ab87120eaa7b9c4190fa21e0a7b8c829101d1de641587789edf17341d647d18e5a1f427b6c8290eed1e363c68781903a1e027b5c13d028200b27b4c13f027600b27b3c6af02e6153a7b2c587083a11ea1bac35f06e93d8e109827b04b13d8628985110a0226ba7afc1cf03ae07027aec1d103b2070210fc209043d3d6e37386df02e20cc27acc63d1df523fe24e88fe9eaf124c4834f5580c201940f44f5180923d42721c4c10996390a7a9cf531eaa00c401a8d7c9eab3d4c677803b19b53d4e0198039007e33727a8c4590759) (ReplayFast.packedGroup 6 0xc5c802c5ff200944663a2876ea22f0fd45b651158c7a17da889c09704b144460928f8d0441443e26b84e7186a44361f485d700b20ef2885c12522133e3410f510787ba175c80351058c82440e1b68367052144062738e8ea1ff193408184aaa1fb00d45b650e9862e3092483c50d21d12406483849d090a2402483c907090e2bd287dc4b309f943e601f821aa1ef02740498462a1eb02fc0ff81c0a1e701dc878cfb3043d0e5602b803700ee3f5c1ca50ef82fa1aec2a748318e0220c2876c0db01ba00b218fc1630d420c7a875c68305d943a609a866f09c5439e2428950a1cb435c01650e39ed200b415182e89f77025c10a8fba961f2c3c24b848515ed3e8e0f881650aba3e8c2c850cfa19e26a42878988a1c3436c4c250df8322064c6c350dda1ba29dc2ae89cca1bb156c2b689c6a1b7147486d4b07828613f24a2c55b1289261686e8b070a3e261286ec5090a16262286dc51b0a0e26ba86cc66f0d193cd67fe844508a63cd286bc113021e07a286ac5690ad6156450450d392ba184c4ac50d18a3a144c58050cf8a3614444c150cd8ad215ac2b18a029247124c23f8922a1970da40b881e8a10f038c3149086a19305c419950c783fe02fc06e80f4a18b05cc2118550a0af1594289901c961f2c3c2418b44a06f08cc1404ff3a0ae3fcc82b8a79206e425c05f849114b9423e12e862d211d40de82b9036926b431449a84871689431624e84851245430631a80e508f93fce8608a788f4705bc0708ff286430c843d187aca18708041ab830d2025430624e88eaa0af0a3482b507986a241e27d2c1fd1f49415e86088ea8d531aa482b50c1890e1c4c41d8a64a0cf15d483350bf8af6190437590bd86b21b52484d0bd1246120c48450bd8932121c57b50bb82e235ca3cbc79705b542e602b8230a15742ac0cb50b58aca07dc85a50b7828613ea85ac513106320c42c850b3884a05ec2a850af883a42ba858c17703d142be36f86e3215b15440ec8f7ea1571d6c3d250a98ea61cba853c045018542960b2853ca14707642a850a18e46168284fc0ad0e921f0284ec7cf0e49426e2f990998e461ee284bc1ff1fb542562899038a127028c12e50918ea61ebc1bb508f8c1a3dfa846c7131075136e3d481650d3e072c26d853ca1170f0c23c41998eb20662844c25d04b218343d05087878611f2842c6eb0c81420e08f8194a1031fa43f9507fa0be0e627e8c0bb1fa141f60b6816f005941ee0df86531d1d41e60b8900aa0ef1b8437486d4a0eb1874839c749102d41c633e86faa0df17cc836c7230ed941ae35c8332a0ab0cfc82a5059867a4162834c5cd0755419e357904b82e6412a832c1ff017e3f6a831c7231021418602483a6a0bf1dd43e0440f8d52103c29f505d8d76154a82dc6750272139282cc6a10ada1c04418c7f310061b123d0c17d0aa11d763ae88308db71e143d086db04d9415e0b4853e8c5718ac32050558e060dd2829c1730aa141462f383d4a09f076407a504d82ca158434f853ea09710742a8500f8b9240068238ff79f5e18727f9c42101493fbe20e8fe982fa1aec2a84fd5877e11e27e4c3bf08fa1bc427d4fb783de1c341ba46db8db60c827d2c70f06e93e8e7e481989f13026406547558eaa1ec2740c1650d3e3a02394c7290f793de62338463083a16027b9c1cb0ffd20f6314847c907718a43204839877e13ea41bc701106b15b42c848338b823fa2417c0451f490aae1b582aa905b0e047d1482b87d2403a414c0351f6d208e3838fee903b00e47c4481b88a63fda40cc0372001201e0478f72875b0e341d6437386be0dca3fcc3811fe51fbe1c08fd48fd70e0c4034221841208823dac2151ef10a6e107829a8437082410d437786be0dda136c36504d90946106825084ab083412a4253841a094a1dbc383076d0ef61c183bc85bb0d8c16e4231841608c2117c20b045d09be1b2826e84d70d941354419870a106210ec2090439093e106824e853f083c14f437186be0dc21cbc381072d0e4e1c0839287370e041cd44ab870e12aa1dcc38307710eee1c183ba8e7f1ed439f47b38f6a1eca0e5c7f903951d6e3fc875a8f531fe43f547558ff21d52007c7a9001d1dd63d487748e931ea43a4473d8f521cf23c9c7a90f251cae3f7872a8e8f1fbc3a34091903602423c3c81b0f0d1f8641187e08fcb208c3f24803905e20b23f4c82f0fd11f7e41787de8f4720bc3d14769906a1da23f3c8350fcd1e8641a87a082d720640b547a790321e9a3cec8190f391f5e40e87d68f9f20743e74745903a1d123eac82b0fa91e6e415879a8ecf20a43b3471f90521c7a3edc8290fb51b7641e86dc900320dc36e47ff90761b723fec8390db91da641986dc8b431ffc2d047678ffa16823b2c8030b411d8e40085a083971d9c0e547578eca072a39fc76903951cbe3b181ca82d71d5c0b540918e7e0242007c72f001d1cae395800e8e4b1c94007471f8e3e003a824c04b1ef50c7e1b0831e86430d84190441b870a106a20bc385082d12b61c384ac9c87133c721503d842a40f281cc1fd207139f61b48e7ca0270d9c8094f9187123e4280dc389203535ce1b48d72a0330e3c80c4fbd8e1e3ef27fac6031fe93f4e1c68fd29fb3196c7ec4fc1871a3f02823c5c904453f161c68fc49f730e0c7dc43a987120ea27b3c5791ecd0a061b6828084b3)) (q (ReplayFast.packedGroup 6 0x1dcc3df839707ba2e0a891cb69222f2f3488b8c99181a0fd40219123043d445e5e686f90dce0fa488b8c090c82101431e844915d544ce2a18099097610cc00e85ab047944be01b83e922471dcc3df8fe6a22f175c1f48059006a4446110876b0ee61db43e1873b0e461fae3f58075091217c287ec36906da41be30680a304c107862e681e099a700d41104cb588761862618d06d0be107962ff876683c3078416e8c3103c930be3a7812683cb2e545e68b8303ca1be423e836906d60db480d8f7b16d20044009802f009208f41108b610b561dac21882611efa2e1c5b8846b010a309630184189657265c58fccb5154d244601a80331791078616e8bcd0df207941b5836d08fa07847bd8011002608f42d5843083c30b745e681e50df211f40f084d718621bbc1b481db06d60db480d8f7b0022004c00a802f0096012411e8fcb0b5616b413082ad202230942a98c2f165632c4076890f0946244a0f0cb1f18620b745e681e10dde0da437c81e503b60dac37a836d20363dec1d2801100260054017804b009208f423e8fcb0b5616b42188261055a309448884fd0a4612ec2a88243059e1b4c3354cb585e20bd45694b2b81da11ac486491181da244258fc2dd179a2c7c6698cb507d2175c02c83bd0f921dd480d8f7b183200bc1104b1f98621bd416e8bcd03c213ec4c8815102ae41bc58f851906222caa837d04317b130c661882dc988b1714837822081b303640e548b391660bcc45a4c3981fa444261ac64d0ecd30c65e683690df207941b5836d08fa406c7bd801100260054017804b009208f42d585ad04c210c41568c25087a30be5f28cad18ae2e1c6088c6b07060834041805901fa2fd487c4c25978a2e645d98ba7176e2d845ce8ba50706083c07e8059011e08845fac72b0ee52f361b5836d1743179c034823c8b7f00fc0a79110888f16ac00d823c85bb30d4622844d05ba2f342238c310b7e448c5fa90fd086e111c6188c35188a448c5fa8c251742116461c8c2f187b172410f8faf1f0d30be61a8c4505ba30bc5e64c25984a448c5fa85c9186a311416e8bcd208e1dbc409861d185f1b0c6174447986a31142238c3ca21f010c2e58c498e5a0e6a620c775043d30d68918bf5189230c42e58043043e1dcc3df8c41186930be1658c2e988331246188c4105ba2f342258439174230e402281b51f11312662082dd20862f322dfcc490c7a309482485bf22462fd4874c619102e1dd410e4c41a2462fd421b8c411862115c22e8c3917421724612803b208e02147e0c76b0ee61dbc7be87471026106405684890c31310621b8c3da2462fd42e58043043e1dcc3df8c35a2920e5a613c0850ee61d1c0584b6d8a863f0216ec2dd225e448c5fa803f16da309c62291410ee61d3c2b38120984f2db416e912f22462fd401f90e922821dac3b9878b0e9e048461a8c3d226e0b0c159869b185e309c19c833f053e165c32191330cd530f62e68c491862445c8a087730f7e448c5fa803f1fcd30d68978b6d22462fd401f91410ee61d3c09082dd0dce1bd462084cf098630c461e913d0b9a194c5d0818d185e0b0c369869d0cd530ae0428fac96db30ac620815116d930ae6248c2b0d36448c5fa82c3185e43e43b587c30ee61efc5b691430ede204c3c582b3184e44bc874910f187a0e1c326829f0676448c5fa85c50412309489c8c310ece175c30e8c35086e0ffc1d2510fa21e14a289cd12317ea00fc89c5143a2462fd401f85cd189230c489cc3f51fcd30ae615814f16d90b76897912317ea00fc874836b227231148a087730e9e049416e8c2f0da60b0c61582f105ee2ac4333914685bb452c89791410ed61e2c8918bf5007e1dcc3a78127024a450c612876f102643a41b4835d06da0ce419f86170e1a453461582b3184e0a6c325864702660b743ca8a810c421ff28a6d12f2282448c5fa803f0ee61d3c09290e906d20dac1788a96a29744bc89c8c4522821dac3c5912317ea00fc3b9874f024e04948a18c250ede204c874914b185e063419f8ba10c3a44f42248c30a29743a416182b91856309c178829ca28f451c5b6514987da31228a3d12317ea00fc89791410ee61d3c09281270ed61e2c874814f02a230ac62082c305661a6c6178c270cd60ce4321829ea28b06e41ad5139a25e448c5fa803f16da45043b9874f024e04940c8814f227145068918bf5007e45048a1d12317ea17146245141a246087c5fa5139985e0b0c61550e9a1d230bc1619136a1d344e408c81d303b60d9c19b90e9174206ec0c689baa1d345048748c26a283448c89fc2b3048d44f62e68f90a2770cf45115139979a0b1c89bd123048d44ce8918bf5007e087c3b78813226630bc0c68191174231147c88c31184a44d6224861ca2671b4c6228c250ae21872898c6530cd544be07f80fd187a309c896c36906d644ae08a865b055944760248f7a984b17fc88e8c24a253204c30b51278436446688c80ac8f1b000c00282550f1a0a7a874c36906ce288c89290e8a247448c1668bcca247448c8928c25048a30ac1b482bd0592309c617831716da053c4a4512586d20db4889512385922e841228c2b06d2074c0ed836b06ce30bc1668bcd037606344db89b913760bcc19d8a310cca2732510ca4105e22882890d0730161447e04180b0a23b0da41b685f90bfa09840518c38a237) (ReplayFast.packedGroup 6 0x1ecc413448f995a30245ce848f0c22165a3c1cabd0aba27622cbc59717920b1c6004597980a30045fe81d303b604648a18181037e010407e87831832133c093874b0e9a1e2c3de912517f20c5c14f859707d60e623c1c69b105a1af460e85c7008203f41c080c504160c5c2ff87910cd6168c2d28c210bb21e4c3268c1511e6304421f808f1fea201c3c184690f7e1cac1cb805100be0f641e98c0c91e7116c5b64793853e1e4c3b24791808203f43218653053e30543c884c9185d20b607e8449105a17e42ff88f2905b171c0209171105a13241ec91731829450e6029145228545ce29584e707b630328b3c7090d1a209c3d98376a2b31c241bb514586d244945fc83171372047c4a45143980a44945fc831706d228aa519c33f146518466568c09091e0b0c600448f973a123c3088bfd018a0b4c1b4836b180a44945fc831714251846165861099af042c0974c1d97f2335c559c5a50b6619aa558c2cb0da918461778bc909a23074308896b8da60b3a479ccd717f11846177836906ce4514167448f8b8e2ff406282d306d20dac1b3848f1792184454f8a9705ee2ac41658665180a0cec5594611818a0b4c1b5896a891f2ff406282d301fa01048ac8611024a3fc43a687bd07360dac24788f2a25b166c14e4cada25a32b48b382bd18122e7460a82bf05722f248a184c922e5456606280e922b22da28b9cbc9180a44945fc85ff089245c6020836906ce0e6c3e087bb0ea2204c093861d067e0cf455b516f88920e6a8b6c5d9195145ae1f6814f1fe145a67b6822ea2cf32b48b385c3057a30828b3c2bd1811459600a8023018d458e00d80c6a2bb0e64394c7290955450e07b9142a2b3015c1f79136a29f015c0a7807099af0da41b68cd69977015c03b4cad84320acc5e6c0c50452091a5c3c3ed072d1fae1fd87ea96c33ebc30c472180b232ea062d15d0e4217145b080c51707087c3b682dd8e462eca062cb87018a2e0c22c8b6122ba1c842e2843705ba2f34656863d0bfa444630c8c419882205a5c1cb6122ba1c842e2821f0eda1c8c5c18bb38bae18f48884b83a2ba2d8439085c505ba087c3b987470e762f345c18bb307f63eb4076800900e944461f185f0998b175c1f480590c7a326603a900d0be12fc634585f2970f2d845c38b7f0e420b745e68c990bae45742e283e900b244425c3cb6122ba1c842e2821f22ba1c842e280c5086e0b745e687730f7e2fc41cb4b61a2ba00d401d80430e42031416e8bcd16fe2d845c183e308b2001c5c34cbb88d60eea393c15302491c865ca91630e4232a48a787c10eea3f948ae47218f3e1c9c8b182dd179a32ec5ca915d006a031421b8459198a11ac8ac8c61011e1064390915ca2c717248ae514fa2ba00d40628437229d1c9e5e28b9522c63314042872722c9453e8a78396a2cb45742e48fe4a2c745745e285c9172a00d487e8c61043e020c3934f778e8e3eb23cfc5ff0bfa318487e8cc48f1b0c5c3c6400788d6001c3cf8f76a2c3458401b8031175d45865bf803d16c1441637c86e72209457616e823f22b92ede5d290fd176d457e2eb85f0a2bb031421b8c2105ba2f34606915917f2456e2ff9156a2b3111c16e51578b82175c1f1863d0be245568318618a2a71e7c20c515180220eaa3f5c0590bae1faa8a7c2dd179a0fd41ef8cba96cb00fc4888b64a29b194c808514b8d8630f28a4c2f111ad417e10f905f072d2b260d980ca95332a6417a8ac8a28f16cc130514386d20dac63351419fae0e6289cc083010a314c87e8c9ca26f00dc1cc8fd700e9031616e823f018944ce01b87c10f721cf4391807705ea401a897c2f505ee2852223c36906d60db40f0c25b088e0962062c1e1018a44bc2e285c3181144be65485cb184103160f080c505b9448e3ca872e8bdf1c8c2f74f859f0a0572666c54309692dc60218b71043d32c602c807696e700fc0a790f296e31db43919106876f41fc10f40c5979a0da41b580c516e233345b983b7003a319e32a82ac97c344bc10f43b796e62f341b4836b06da08f42d682ad02120edc64c8c0917ba0acc10e803f18fe1dcc39d8b7f171701640a78076876f0da41b5836d047a16b41568109225a2f341db8c0d19622f840218221099241fa1dbc36906d60db411e85ad055a042401180f70ba616ac89683b7182a2f2415984c91fe23004308c14f16d10ede1c08209008608843b587730eda44bc3e187bf0e4644dc1cc83970be22e1c308843117161d9c23484a5076d2dce5e68c6518ce2ff40218221225e2dca666cbcd199a32641f48b7e999b2f345f8c3dd07ea2e0a5b8cca91976308463d8043225a0afc6668bf10992087c3b987bf07b60e62062cbcd16e232a465d8c2100862e541ef80c5178a114c89140c5979a32ec1ef8043018a331421f91238e5a1fba66bc09704c103165e68cbb07be0164021836b06da031410f80110ed608f43e19122818b02645e68cbb07be01640218243043e32343b9873b0f7e01d403b87ef01d2053c22880c517e206d466b51238b56174c7e284690775445e04180ac96e3445c8918b7f226e2e1c87e91330bfe2dc2899d137170e44e4321864d17152e4639185f09717010c5e6836b06da2e0c5c583dd043e1dcc3df839708a2114c5c8913316c144e602183812272083c6208764a2732f342eb8b82a26f10fc0218bcd043e))) (q (q (ReplayFast.packedGroup 6 0x2edc6554bbd8b0e40542d9858b0b1212dc0118435198e0e142d6801d1fbe32f45b68bf3097231f410780f712e2035c35e8581030200e404281210e961c7c02c8b96975b1bdc37289a18c8226821f9c3f3172d035e06b899392e222fc2c389b11326263c2518bac936326c465589b5198e111489e8bc6936b161c2c5842f085a004c2d28f7a93632ef421f8cc6935711fc2428994927b2634248899c81af25c42aa88bf0dee1b942c589ab17e6035c2bd864113422edc655845d08ae2f1c66389b1127a06342808c97203a0d544bc49b188d632f445f8501090a120c66a83ff130d26862c58999090a269a06bc58b13421bdc37284850c8226d2069c0d301ae1c7a4d5c8bf0b0e2db46678bc91362128c4d54bc98cca22fc2c4852919aa3d8428489a892e325c466c85870ab62f524b8ccd90b0e25c45e489b092f7161c4bd4bed8b12161c55e4be9808631224b8c9710dda1b945f2c2c30da92f4617482eb054a269611d85bc92e333642c38971134a25064a0855d0ada26c24d2c5890b0e199433090150a52333c66a84bf12f726942ae893e92e3336437686e503aa07745f28c9706fe06fc15f83310daa161c5e8897b12e20cec4d84be58b0e0d645e889b117ab15944d24bd18ab62f262ab89aa9337161c2c58fd3085a10bc5e385f90b56006c7ef8cbd0706171c5de8fa1103522fe2c4858b13362f14243828d117d2f162c4858b133612144d64bbd8b0e162c7e98453178d2ede2648bad9706333a5acc7450e6d2cf62c485870b162d642428b3c974f43c403d4ba58a362e7666a83fb171d2e662608bbb16db16242c38b6c9707194c80a4b7b837615fa5b6c10b096d2c1e3438528957b0e3c7ec4abb8d0e405a55bcbb520762e8a4fec55b13f92a7e35d817d06652a5e03490509507159441190270d1925161a78d72928325144a04a2d8e2e1a72515d0990be10fc61f885c317e127660e6904e93a702142fe8fc0939f1d1c7ce49738de219024b7c4ab00160ef2479c51f131d20ce3068432905b17045c14827889e3e5a403c3110a5d1ef622780ed01651e46042844501591d9629786c10e2e1bea396c57d02e61612390c57d0b0a05cc2a946c18a5e19e4293464b8bfa18f465a46478bb2015c1174411810a17f420846178bae0fa402c83ba8c2317f420c45eb8bae0fa439045418bb242e2290c5d707d217ca247c3fb1f351046222841887370284051833286bb1a145834343807600d4671426182060a7c10f878b0ed5024604882c31799093e2e580430e5908b6884812682d7040c0b541d38b96010c10f416b8c9a12b2048c48f012232445d6816b224a313a0b5c0430b96087c3b687230ede204c3b987bf070203142ff9135192a176441983f516f502462478cad03a6076c0488baf174e2e640dd80430b96087c3b587730ee21dbc3ba874f0f7e204c167824f0f1603f414f86430b3a0a6c7698381018a082c1b4836d02d62e945db843f045a0e6c1cb86190d7a133c5de869b0cd616941308bc500fa17ac38f822b1505093e07e838106d60db41b38317174a2edc1a1822d0676273c12789d286870c5c5db833d0459093e14b8182845b10fc2fe861c83070314105836906da08b411587650e3e17e403e82608123123c656809117ba00fc63282cf0b92087c3b587730ee21dbc769878b0e9e204c127816b8f4e0bbc07e80c506ba0c5c2ff8183053e0a6c12882550d821afc32382d704ce099404587ff0f7a072c0f5816a849f4494629418982a201da0c1c0fd018a0d7418b85ff04a2095414f8343068a0a6c30b826704ca022c323864b0e1a062416b8f728123010c2e582cf043e1dcc3b787bf102602445ea824f22de132426884cf18de31dc63986530d36060c3c8866a830716944798c7b030631aa127c0430b96087c3b987bf189a104487e839b087e31aa048c0430b96087c3b788130ee21e9c3b5878b1da61dd404885210c220c5c2a08251049e16743c9c00d053d150618b83810bfe150412a800d05351506062822d05b20b5c1328267062e082c1ae85ff04aa1d94045864b0a82185c1a183450e1a07bc7b94541862e1e4c1a08703018a08b416c8267062e3fd45f2820b06d20d742ff86c30d7e09543b28bed0ffe022c32687a917d215042a18a2c8f270da41b3833f144505ae18b87a7068207d438183770f621eac0e587690202022c34f816a8a43010c2e5821f0ede204c3b887a70ee61d3c3b5878b1da60bbc062836906ba03f4208831705360a7c16b859d04a20954132808b0a421e4c36087bd023e0d040fa837703961ec23dec36906ce048419f896e8f270d1408f89728a431af489a44118086172c10f876f10261dcc3df9125099e134426485cb18b2317462d86530d36104433586bd226a17e42fe88f318ad10462e580430b4a23cc6308c57030710fc5c340918b96010c3c987bd043e03f41c080c504160d741b5836d06ce1dac3b9874f0f7e049c0928399073606240c181910a420ce454f8a8505ae0a5c116822b0ece1c7c20880d101221d5a290c0c504160da41ae836b06da0d9c54b8a81156e0b5c115871f01a20c4455d85210e121d7a3dec0fd05de172c02180c506d20dac1b38317043e2a5c55b877305b21d3c3df8127024a0e641888189157614848b3479386d244945e8831714551e4635e85ff226918468928bd08b2f) (ReplayFast.packedGroup 6 0x1f42d280b12092114c62a46dd8b12161c36e47d188d61772352c5870ee61dbc3a386a48eff1704247473f87ea1fba352c81301621874322c18111811106220864516da029c02d86f703ce1b942c481d50b0e190407a86490d4a32fc31e80ed0dbb24a449884a3125d1a9604285c10c9641cc7d646498b822e24325880f102a3df43a38411090e1e42322c031171200ec018803d014e2dac5c0802f00b61bdc0f386e503aa1bcc2c585d1048a0eac3208b7901ea001c5c283ff171e1a7434589348c7f06dc2c389928c030fd4899400787c6001a2f6c5d90be1176e2ec85d70b3f2fdc81d8c0e8b1f07f4387853986ee12a67df90388883016c5f384a90a722f7c2e1803d08820f741cb87b70f8611ac30b8b668767161c1d986d30af914e61c2805b0a6e1bdc372858b087a11ac1f185390c8217042fe863d08222bd445287cd1efa1f441ce8723101e1d8c2f686150c861a1c35e866a8a732d9c05381e703aa162c07680f5121912a65f3805b17c614e42c5858920762f3c5b380570062247c5f5820b010a0e1429b85c10bfa12a4402848e89531c7c25487668a7f18f430a453b87ea2d9a29ccb67014e016c37b81e70dca07542c380f50c8203b431e89308a6f16242c585d90bae2f3c81d8be2876b0ed42ae8a008a6b162429344dd88d603b448e44ad8d0e441a255c59d0b3225ba238c5890b1617642eb8413986640ec64d43b58b0e2d4a0b3c5890b16310c81d8cb6829316242c585d90bae035e623903b1971034e2e28222810f16242428b0480b7021c66a8b83199e035c37286f300b633640a484bf17e60fcc163869c80b7035c0438cd50a3e059c64b805b195617345c18ccf0b12162c89e8bc7136a331c069804b07560f641da8181076232f481d8c4b172e015c01880ed0f7a2d6403a43b189b211ac1d843f38a3e16242858b4c876b1b942c481d503ba161c2c082bf058e19944a2837f1ec22b72069cbc7010e33540b38c971706333c06b858903aa07745f981bb031a130c06943b3a27a07540ee858720862dea1d8c5890b16144c599408780b632ac2e68b83199e079c2c481d50b16149c1ff8087172e32f45f9804b0762336489e83ad178e03d466380ed08d6247448d43b180b632ac0438bf3208610dc2c4852707fe32f40b38c970b9a2e0c66786ed0dca15541d88f510daa331c361846b16390ec62aa8b9702ce325c5c18ccf03ce16240ea81dd0b0e2f1c0e080f501da064c46788d1094623320b3c14905962fca0a4c0d7010e33540a88b96810f035c2c48529172e1a6c0a78c8e80b7021c61185cb00862e0c667805b098a33641f9821f0ee61efc1cb84371361021e02d8bb70825016e043805b0082010c5f88bf2810f172c0438c2281a7142c4fd4087848a035c64782cd17e6053c5cb405b9706333c02d80ff02062fcc15f8c7c80b705241f983990f6e191465e858909fe1f6c5c18ccf070e161c2c5805b166a22ac5a484ad01a60ecc324871f010e059c045808d1151059e5c18ccf0b0e16245a484dd01ae04d42c58b3503ee2d7c39f84710b1e1b72043c0d70b0e16245a481350b162cd40fb8b5f19b2021c39f87fb2072121c2428adb124e0a3c5a840878b0e162c040808d178e331c02ec45b1fa5016e0a483f307321edc3228cbd1706333c2c3805b00ba14dc29d8cd9198e1dfc4cd86bd0af901762c4852908d6035c0fb87db0f862e0c667838716be331c5e48c63041a034c04384ab0b360ef40b3864900ba3e2a0b3c5890ab619945a74087870e129c1d8405b82920fcc1cc87b70c8a32f406b81f70b121eec4098f7d0f861f045c18ccf070e2d7c37b86e50b0e162c59988a3026a137402d871f077601f40b385990bb60ed46638bc9085e318c04180870c822f1c0e58b3708b618fc66c85350ffd0ed60b380d703ee2e0c667838716be10e429c859f0e7e1b7438587010c29016e5c18ccf0b16162459984dd094e035c09a88a303ee0e1c5af805b076a1d9c2fc8aa90e7e072c3f685fd0d4a2d7c663853f1792163c63186010ffd2aa62c3858b0a6e14ec66c8cc70efe10b2454cc01198d177602f85dd077519162c480d70a521a6c64783f303c61bcc2c5903b18960bac5cb814f00ae44dc5f98487057e2f545544413859a2fca1d8c5870b160ecc1d8871f0ece01f420985f9086a331a0a4c3f3073233543e087490f6e2e0c66780d716be1b942c486f30b0e162c285851f166622a45a48b4d0d3a30145a7855b19b215f42c084370efe06045fe8cc702920b1c5f941498d3e1c0428581f70fb60e1c07f81490956034c322873f08da1b72602c0d70a16162428f866516990fce2c483d907e6149c66a4b1d8b0e162c5a18b1d0a661164663491f8b12161c25b9015003a16b47ef491d8b12161c2c5891d0946247a5fecbc917f91dfe29d8169198e2f2422d8c630efe2f1a600cbc918c52ff622d8c63223e2f1a2cfc08900b610642cf800e888717f42218533082d2fc61668c2297ab0b4c63e4a038b0e280c2ae8b549793161c2c58bbd8146183421a49b588ae26d25d6c0ed1199264e369858091831af42c048bf8036030a06bc8bf03ce07542c38bbd199e035c5e380f5172e03b446084a3117925c6076846b1175035e5de8ccf0b0e25c406b86bd0b02264c22e81b5175a32ac2648bf2977b264c4b88b6d17e62ef45e3845d175a)) (q (ReplayFast.packedGroup 6 0x8345c18ca3182e30fc2e18041099e33241208c8508822e3225ec3f3041a13242618ca5075e162420285268883405c0a7868710550fce2e6820d088212f47c88b8302323d4c4da83f30c922d8a1f9c1191ea626d40f381d509ba2e7c60983f3182d137602c83e90706171426e90f1196113762e282090292054408d821f0ed61db438f87230be61a1c80b8cc1010a2efa25ec4dd170612f42638c17171a171401a83e900b214dc03b814f123a321225ec4dd183e2e4c2e283e9097a14de39e880d176512f648e84bc89bb2e0c26e84cd098e332226ecccb09863342220c4b71706079c0ea823f16de30fc263863d188e44f407a8441174512f66458b93091f00cc5c543f381ea1372106c20d186e0fcc11f848e882705444c1420d87e6123c3c18a010b12162c48f8ab7070e173c10684bd002201341e8841307b214da25ec3f3091e1e0c2e7820d123e2adc1c38a01097a104c1fa853790321ee43918537202e28041fa81490d0e401a29bca0102ce05442058982897b280437b86e507560ffc0b381511341083648f8ab70a6e13240b3820d082512962e8820d809a0832247c5890b16167a1f9c3f30a76123c5b68ab6891f0e1c1f984a50a7610b44c980450b12162c24784130b9a22947c883ab096e12f481d83ff188e16340b344bd940200d42e28587097a32bc299863d16a1123e1f984a5140220643dc8723140217140a4848e882716242c58412894b10b44c9853b0b8a28040a485890b0e162c5b68ab70b7e40ec2528c9b07ea13143528cb8894b10b44c9853b16da2adc2c585890b8a16fc81d8387140200d410481490722229425e8caf096e14cc2fe8b3d091e129485048ab87fe14d22dfc53b16da2adc2168993008a28040a485870b7e30cc1fa84c5188e1a960da857f086e22aa2dfcc370b9a3e441d58c4707fe12fc0b343f3940200d42e285890b162aa40b383f317062adc26484c7097a40ec61983ff0b9a45441e844bd993632e41d9913d136a10dc4c98caf043e02142fe86a487e70fcc5548167140216fc582824313610fce07f80fd097a2adc32d83f2960b30dc50080350b8a087c3b687230ee61efc2c485bf13622c141ec869b0a592c160a48589073217cc619868707fe14b2554ca01006a17140a8853718720fcc5f68ab701fe442a29bc4c30a6d27ee618821e897b16242c380f701fe12f455b49af8366429a393c03f043d176e07f84c30e4d0fce2c4858b13f505262eb85d90292059c48e83f28293175c2ec81490a6f2e0c55b42c5807e04920a4c14907e6175c2ec8593058a0b1c2ed8537007e03fc8858151140112de37b86e50c8111c63dd88130c2905262eb85d91706052455b84c108e105262eb85d917062adc26184bf085a052489e899287e7175c2ec84b702ce26bc216899315522adc1f984bf0982052489e847087e717642eb89b1096e059c34586f30dca1a741f94add836a15fa1f9c3f313512aa64d78b6d0a7527ee634903b185126be25b85d70bb2059c4d881530de61b9434e868b0b1226bc28089a8896f17642eb89b10b26162425b8bed140227ec55b80ff0a4e2b742388aa90b7e0af42ed4aa987fe2aa256ec0ff099245aa55bc5890b1630fc81d8cb293f727ec29d44b78bb2175c4d889fb0a6e28040a784b712a62aa62eb8b831966176450086f703ce1b940ea84c9098e11c40a4913d176a1b7607a86410db912de2ec85930ba616242c3858b20760f3c7ef8c2916de0f641ff801d01fa053c2388ff1099212dc61f4a018b12162c5c2903b16dd27ee2eb82cd0bb6162480b85270d0e27ec021803508e20ffc5c249fb87b2164c10f876d0e4644524d8c5890b16320c81d8c2c93372db461f49938b12162c55b45db8b12162c2ed496f857e2ffa498c09704b924be15f853a923b1a6c80b490d8e7a1f22468cb350aca2d0a466c439198514ee3c18bcb085a2e6c02d853b119a088401a8b66919b18f42e28537186114ee29d88cd0b9a2f7a467c5870b16026421a48cd87b214ec5ef88c180920eaa452c5870b1611647e9478380b61e0c45282cd0a6e2e0c89e8beb17be170c29d88cd086e116c5f385fd11812336166805b0f06229489e8bdf0a76170c5c18beb0a6e161c2c58fd317ce17f421f88c1870e0af45eb820f0c9a1d8c3df87ef16cd22ae3f79099091d021e37b86e50b12162c5798641010d22a61f383dd1949229621682cd173508361ff83aa83cb08342e081e48f070b342168b9b008e2fbc37686e503aa07742c382bd05922f5c19881bf17b61b543618783062e2f4c04b8259104f0a1430f47ff8046004c09747ed890e299a216c05b085a029c37b81e70dca07545c18beb0c822d9c07a86dd8c7a110607686dc885b10b422082cd00b62f245fd85ff0b82209c40a87471fc62daa31fc057105110b6216805b0bfe1714413803b0b8a3102216c4411792016c37b86ed0dca07745e9842d0ffe18fc1998c510c8218f44e48a2f067a16547d790468c7f2f2401d805b085a1ffc31f8c5f0fda171431e856d1f611ffe2c3843708aa15fc62f47ed807617142c3858b0fd910b601d85c51792161c2c58181085a06dc62f84550fdb087c3b9876f0e8e204c058807d086a17e4413442d830200ec2e280a703aa07740e0842d0ee6411a216cbc90e8e1efc216843708ae2e1c62a442d9792161c2c5842f085a) (ReplayFast.packedGroup 6 0x42da48ec51115050b6e33882da92031f2448048cf82e6153a415c6b3105522a603383d087b7400c6b283db1ab9228e0eb81cf037920ae0b984af0aee153a3f5c60508691f2624c8497090624823e2c5df07a51d9e03181e88e53126424b848b12291a9611c82ea8b3f07fc06e81e88a6f167c352853707c63582352c6a50b3f0fbc2cf46a58a6e3562324c3e51d1116fe07e820e8b3f0fec1f28f328a6f0fb41ed8d6889bb43c403844bd8b16037c0f444ad83ea0572255c55d0b21110631685bc8803195433543e78142151c21943b7812e097a1d8c5872161090635882a1069e0cc40eb82e4845b08041bf40878ba2406a003c20d03aa07740038087045a0ec45df842d023209041db81bd085a33440c786f70dca162c4fb8641090a27fa1dbc6f70dca162c4da83b719810ec611680871706083437b86e50b1616341d88bbb199610b44da8241197e0ede320846b0c7a2cda1d8c58d041a08b404384d9076e04642168bc1096e26d45dc83b117890ede106800707ce13641d785890a7609042048afa80e72434039422d810e2e0c116820d227a0eda1f9c5cd22390ede45286f70dca16242c586410b1a332c661863d08d6136459f422d810e44f44528b83000e08342c3858b198233446648533096e18f42358b40810f001c10683830292161c2c588a9045a170c1db842d0f0614ec5b683f3010e2efc60d8cc918ea0824021864d08021d9c3db8397082b10dc21f8fd3198110062fc85fd119e3302043c3f3076e14ec5b68783085a08b42e18007041a22a40438ba917762e7c5cc864d02061364021915c810f0fcc1db853b16da001c106822d075e101c3c18441041a22a41c1808717fe305c20a84d90c9a040c2608728810f14ec2e1804308021edc3e087b90fb61cf43919107010e32c45c68b7509b243fa043c503010d10062c38397073210dc56e84008883170c10688a90706147c883880b0f7e10540218513073110565b58c1709822062200c4c10996332a1f9c92f076f08b41208007041a22a42e1804107321ee439187c10e7a1edc1d78589080e0edc1f9850b15f50fce3e180410b86001c10687eb171d0ede003820d075e101c12088a9130508b61168b83194508b6116820d000e329426c82411152162457d820d075e1002116c007194a08343c1853b18162db465184d90b8a329410688a9075e16245c08407006a2bec28985111055083e01f822c824f06cc7034007824e083c1db8c0b041a161c2c583f3085a2ec44168007193e233c7e985f9086e455a1f9c127041e0edc60585c5041a2ecc40687750e4d0ede10686f70dca162c1db83e900b20fcc12080330b8219045d9863d10162cdc39d848700e90fce21683b7041e17041068bb3100a20343e187750c2e11ac1f98fe5173d0fce2e088a51fca304a1dbc5cd170608342c3858b171a0edc2168b631f22229425b8b93171218f4235853316810ede1068241096e18f40f381d50b162cdc2358487171224a445280f4841f08fc1f94127876e1054220820f041a0f742e184ad0f06090402080ff09560e643e0875116fa049c5b144ad876e1104107820d095a08341ee85c30482010407f83990f821d443ba821f180e049c5cf44ad885a2e7c021882c876f105410782c9076e08342e18037095610b45f08b9e895700dc10683dd0b8609048a08b8a876f08341ee85c316c62dac2168039076d129e2d5825a882b083c10683dd0b861054021891d175610b41dbc241076d1056107820d07ba170c2538b9f0f0609040208414894f08342168241094d049e0c68126894f0f740a485c3085a00e42534441841e2e0c1f98bbb095610b401c820d07ba170c12083990f821cf401c8b8b1719083e10683dd0b862e0c1f9820f0882090402083990f821dd411f821f182d12ae1218c848883170c2c487830a762db42208c16882b0e643dc872302921052209c7071f450b7659b84871251083e1f9823f041a0f742e1820f082614ec02082dc88270f742e184ad0956104a256c3dd0b860b7616e8398895711441c982dd85ba1ee2253c3990f721c8c20acabb0be5083e1068241098a14ec10784138b0e010c60f9017036a19942c0420f898a0f742e183830292105425384130ece0824107896e8827170c32682bf08262ffa253c5870ed61edc10f8397183e10dc56e44158b8617e42fe88cf1826104e55d8b7087e7104c3c183f3188624741234413848208342098c3307ba13742e183990f721c8c1f98c43095a405a209cb83187e14dc120820d16de00cc20a8c3b0b82104a20acb6f0232079c0ea81dd136a229462381bd174603d40c78bac882701641c181490b12161c2c5846b11462ccc59a8617094e1f243e2800f082a16821f9c20d07ce12f41f98c33095609042098b6e895716242c5842d0a762e8c5b688a5187e30ec26c846b15e50fce10683e70292170c26e83f30f0614ec5fb820913360e0c26c84c107321edc3e187db09561d9c32682bf185114de2c4858701fe03f461f8abd1851137602080430f062fda25ec4bd041a0ebc27f8400897b12f45d1858d227a311a25ec42d07e709041068589170630fc25b84d90c7a2d2a120cb8304821714106858907e6133c264844119910fce5c18241007e17141f9820d1946130c652821f15761db439185c502920f8c2f94441960e2dc2120c4bd07e6)))) (q (q (q (ReplayFast.packedGroup 6 0x19c44ea4aaf880a102c5f5852893af147c5cd48838cc21a3486c84410ce2220a4eac9d50956409455749d593aa155c4eb504f98aa2f440e781df01ea412e05b80bd1ed12f461818c5517a126961818c5502862f6c36b89a48f2b39f43ca8d72a08337ac1fd8ce8a07f073c0ef80f4a05b0c0c651501f9272407c177902d194628c47d2502d9442256a80fc3770e1a29e280dc2e9039e03d280ac3391291400e28f897e9ffb16bc2054fe5929a047c5244fdf87160e242014f938dd605d45f1833496633e4c5984c9b89fe326a5f5c5df17d53f6630285bc9faf14442b288309e6b3ff422a8f349f8b436c1ed48358dfa147c41a4f45a03e16f23a8c7511019326e27d90e091fb1be437b8f45207e08f247ac1ad040923c608a84ba918b0a8464d83309167231445982f705ea23c2462c8fd118a0bc447a4fc1879601aa492c48312493efe1e1806a9f6b17fc4e94c6b892e31aa158c17105620cc27d8c491157d2f8e37c86f7021a2f8a7d1c52f1f3122762d885b70c6d0e361c5838c90b3124442c856711393e8627384049f3b177c1eb45af877e14a21c6c38d0b5e3e5e06f84789f2712442428b1a9f2303740354d87806200cc6c34f8b8b922dca783c0351f6a086a5bdcf0d1e023c1c6a285c7087e2dea61bcd111ad635742e48c369e8b01946594eb580b2015c75a4d659e8a0fec1f18d649e8b35e41f28f44927307f40f881f712713e1635290e29e373cb478d83f51aa53d9e2ae856715f93a0648f90e099b3177c1e74ccf8b46333a66ac0690f8930de21f8bd4911f1a9415544fb986e13ea209c85110aa224c209888e976f2edc668c48509222b32667c5a50c6d16d62e38b6c871f1be437b86f100d613f41c790e48b5f16bc2da4cb38df21bac37b86e31965331e3028430997b025404981e8997301240614cb78c0e097265ac09f03d132ce2f2823c995f132440c4cab85921b524d1c5091345328e15089451937075c1744c978022006c0654c8f808a032c011812e98df0bd46374c7d8dfa147c2b4859086e70bdc28c837298f704c41764c778aba05943af4c758c0e096a639c607212531be37e81eb0a32047c62d4c6b890a2602634c0470c3d318e08f902c8a1f144c287894c98bb12646144bbb8b5a16cc31b4373823e07d419f857306e61ebc3d887530eb62eea62dc1330ce2303259fc32f167e0cc2618cbfd13851e560bc825c8e5f1e54397475d8ae61d72537cc3114de256a2dac5b50c6d31660fb891c98af05c41a682a106613156109821705cd3146303893097772eec0ae4801960e1a7c3f48800989f1be437b819f025a43b40f44c4d863e0cf40b190aa888318c42204c4b85520cc2624c9c9067e29ea623c6f90dee3dd40974c4382fa0d6a61fcf0108a6371261dc045025d13de27c84f702820f4a61cca3505e2285a61bc38f071613da510d12f144130ce10b838f0cb616f2618c51114de254a425c849109616f236bc2a505d11a4628981f7023e410481244fb9ed613ea347c6910dae1a3a617c173097530b607381e89853238424188dc9847026c12e440f948a2894523840f14991d76362875d032d307660e847f0916260260ec97f09062632269c4d309420d7260acc151833122c2418a54982b291c23f8a44966b07dc48e86d9166930462bc9052981b3e1434643238646096a603c2a10f95138e0a182ec827304e42714c05893a1214470490d80b24434486807498031c042b2859097ff128c27144bd83fe12f25fec56d067e2a0a5a2c2a112890b6e09982da8a9715442a5817720212cc65a2847f1661139633784e497f704cc0ae4bf7a07610125f9c5d718892d2e2858b4a96fb01645be915e97e30ca40f44a6f8a26147c5374ba7806a2e9a5f5c3bf0c6d2fa6854815c97c704440f44be182fa05d425d4bdb82860baa5ebd1690ed52f56021905e97a744a43b74bcfa1ae12ea4e7c03b139e445a5e3c03b139e02ba5e2cf9308352eee0e381968f2b1e5416d4b99812a2e625dccba916af26cc2898b56976f2b4423f8ad6976b3f5c03d4bb380ae2db25d6c5d90c8e1dde3bb85f09243248423f89149753147c28889a6963b2c748674ba38e6601d2209c51f082522fe00888be973714244aa4b998342030a5cbca5105ee28d25c5c2f3128d2e1e0198d0a970b06e40644a83a0723efc5414b7da01a01d25bdc05916d92dc601180c2816708cc17540af8166000c05742b1856206ea5b6c03716d92dbe2438a6296db01d45b3cfd70fdd2d960b8833096bf116c7e24b5384fa18da5a8c097018d2d3e19d8a36969307fc0dd4b4387da3f9a5a0c0fd053d28ae5158396967f027c12e4b3d918e236419e88ec89bb00d426e49d38b9243a2130c64d04c116e621d89d2855716e4155496f8cfa25ba59bc03b1059247637e891c8f7b00c43de4b358e0242d2255c1f109550fc62ec83f0966717045d9464b8b82192a06cc36501b12c7628f90d0881f05a42074b078abe3a024fbc5cb13ed1a9609f86a48687010c1a14b058cfa43ea18fc33d063d2bee10c8b6495e715dc8624ab783de4152554c5772095206e1c0881a90330e0440c4a838e1e0dc2500c5871ecd27de02183968e7f170c39f49a1809211647c4499b8b9613445f442538bfe094a4c9c543086525be2dd85b91ed600b41e384fa925f155c84a49298842038423c491f8d0a) (ReplayFast.packedGroup 6 0x1e860a78893129514fe0a782d308d625a2254c4370d7a090c122896d1ea615d422b8479177612ec0118cb707630ec42e084a90a7e152459b8e5b22ad15264168cdc8a7f33942a48d0c89531704486853f0a92396c7278057095115264e790470b723b6229fcd970c7e36a21d8c53f076234bc68a884d19d914fe7448edd109a37821d8c05913a90e3e557860508c5057e142828d081e14bc1c68529051203a405f80b701e203cc05e89f30df21bdc294889d1ed607a45dd8c4718a2029c26b852f07b210dc35e86eb0de2057c1c784fd080a090c2f0823f115a12c42a4845d1f0a18dc29887a1055a00b42fc8051076214fc4ef85d7077a27fe3e188051665277e6b38cf91a1a358c01f8c3c8a7f14fc486910d000600d401987c71bee1f3c20d453f895200d40198df48953170403a8737102614fa1d8c4a91ad234bc69c8d011ade34541c183b0895312a44ea8035006637fa4eac0750e661cd43e1876d077a0ee42c9821f08d63a32254ce891e163e2c71d43b1811e106c10480fd007e42720afc6f90dee14a444e8f6b03d2057c623852f07b213fc21b85df078e0ffc066802d08be3e4c5f183b10aaa1b4c44e86f109520b3c7c2823f13aa40744ff49d5999e2eec49c8a310d1e28fc38285910fe61d642428ad512f2420c4ef468f9272224c4ea44a98de20bbc18182430d1e12a44ffca3f0c7a355c7588f1f00ae16d2254c4a9172d1a3e49c8a3113aa28fc38285910fea208431e868e93e7103c0788285051a18b41df847908b22aba4f6c5c7006e1fbc2da87c100b2015c3ba821f1c9d26ce44589b290b3216451a49dd8cd2256a4c7c6eb0dc632aa4beca21129525b637586e317c9256e3308440881f1994207493b8aba2c8242cc9bd0672289229cc211044a00b2207c28d050a0e341468285081e07640e881df01be03c444e853906b23d740dd812b189d14e6207828d01be0a245db840f03b2036c06f86eb050a32dc42c828d199e2eec1448539127626fc4418a6f179d14e637586e30a721b5249dc40f03b2036c3758285196e2164248828d11222ee45e74539866e14e2450c2f51539224e5108b8b12b521661a783328b2f14bc6b2440f851a0a24207833706b219a4330853906b20d3c19b85968a7314e444988a110b2121422089ed0ace2c52450cb230ace27ca449c56b0ac612444ff45398de22e5c3d887f71272407429c8b571662124445084408b2f165c569849115bd165e4be8a3f09222b3c4ee8ab502c6318a29ccba91046147c248898e881f103c37586e30daa14e40ff80f503fe0a3414286f90dee44f405d80b5034607a42cb889d1ed614a420180671f39165e3168aae8a731bac37186610cd21b54207828d050a0a242bf893b0b2e14e44498adf0882334229ccc750a722edc234844119b2277c00b8029042e214444688850a5204bc70845398a7211045db4597850a1bac37186d50afe24ec2aa82890b2e29bc60e459794de165a441c339144d165e1468285158e2e6c144840f207e1b8c37586d50aaa19a42bf893b127225b42cb8491137e407419c8485157121362e489ce8b2f1c2433086f10c5a110441c8bd1109a0ddc2cb8882958f0a1414686eb0dc613fc36a857f127615545634cd98de218b422083bf207e009423c899309f924ee3788a9f205a05f44a28cb705660af400d893a97371bac37186d50afe1554207828d050a314489e8a9f1736102a60eca3120392e6e27f8ac792da2b1c80e83390922289a563c491137d25b6448901c927732cc123489197362722445c2f305ee25b229cc017004a032a207cb1d081e0a3414282890dd61b8c29c888b0aaa1b54334866105860b241d28247149e084c2f08441019a3cd4571488b911607f438790390ff61ecc44c837691172afc2488ac68a731bac37185390daa19a433082c3059214bc1d2824707b6084c2208cd48a733054207828d0512222c29c8ad0911707fc07a45398a7219a41d24539881e0a24142852f127218b42aa86f1207e19a433086d30f2a2f442208f1b1462213429c44f78de2177c27b8cd8881f0a3414282890df21bac37b86e301e631444458ccf113a0ea42978b1d11220d6405d80b520f23f0c36a8555034607a47b58cd91f8a2edc81c87f10fce103a448cccf0752314464b8bb70f8a14dc2978bbb0dd61b8c49d86d5066e0b0c1648891048e178465980cd123e152c7b389bc927724e458e85550da615fc54f889114621c242c887fb0f660ddc17b90151275224680e8b310a3e3072445c28d05121bac37186690cc2110458e8017004a032c1ac86d50aaa3fcc445849711213fce0fe82130422091c1778ff30a731c2429c4bcf8aaa40725cbc939203e1c241ba48ad8df21bdc5e74899972e253242ed01d10ba125c4de855d1131217642e855d115942863868376a133172c5ea4ae3890a2b8a4b3c2f305ee259a84ac2130422091a849c5e10b792b5e1f78ed695832b5c24b848515812b5e563848315ad1e561a787951f62085c2204fb1869e0aa43ca4ad195a2125c7d8505f8af6276487a49df90aa11044ef497d92fa12444bb4ad195a2122c563505583d6420a426c2f705e62132828c6f90dd61bdc371834f0f2a0aa415e82170b7a17941234b4d82a238524d4cb4d0a1626a25f5c41d08f12e6e19c8a2e93ab1c241bb87af0f6220843fb868d2072)) (q (ReplayFast.packedGroup 6 0x2be2ca9073015d01ee27a806707a901e603d800100f12d2e1a690c8960b04b406081c295ff178c37d4af58ba20eaa579c21305012bb623d900905012b8e0fc837495c300fc10f8f8d02412b7e7a084c71e7521be32984b490db21b4437802c874f012c1d342ed84860bb2094c00700b5048e094800502452b6e104805715af2fd410d4ad38e161c045704a058ace155c5024acf8066453a2f0c6070bc11b5e33f86d685b70bd416d4ac78d5e304255cc68517b52ad609e8b04955f1adc579435186a242ea555c44f0876370254ec449089e10ec6e94a698892113c6de4a318e0e16421c9cf9f072526a621d8efc93473d844d4851f134527fe4a9851d149127ce4a9850b14d127b6280851312a9278622d8f8893bf29542428a5a910728dc44189be93bb125c2458483163127562428b390a3e266248fc3bf123d26ce4f0855d15b526b6288899e934f26cc4d38501135926ce2898b4a931f0a8473e45e18bc22d4a4b6c5fd0bfe3b0a4b5ca4f090a291a4b4c5c507d20164414495b9a8a0fec78b490d8cca14ba47ecc6b130d23c65718aea915b023c6124891912228fa44fc20306aa404a446ca6d090a298242ec1d30b96010c83f47eb81fe13247f847a1a27a1b522dac4490b691a3e27e85288c6f2bfc2428af089bb015c26e44a992ea144c56144138cd21984814440f8916125c44f43b188fe2bd21c7d00315d90e3671b83ef1a01057e0af8d2507da34ba0afc3fb15ad04c60988d5707da352a098c3fb07de3c7a066c131081e057c33286bd0dd61b8c1448285051a033436a896d131e0d3c16586690cc20ae412382130bc20e347ef8fd908c90e3663a84370de22c74074903f05d2104a066c28d050a04c4207815f0de20e347ef89d9019a0e7c1ce84570762084c12185e108120e3c0348cb321c6036c05243b189520ec227bc2f312d112a63328a6e8763103c0af8131050a0a341c680cd073a40fc7ef82890cca10dc07486f10762084412282cd08120bac2ef838f0d7a104e20985c11c9235e43d08f16882722346c384a9153a3b147068ee3029e104a254cdeb1b8a3ffc209c63d136628fa1d8c40f02be04c4142828d071a03341ce843701d23f7c1ec86bd0812177c1d884f7042a0e3e303825b1f6216f2066c403019a118a1c6c665163a0e3c11f85e10486103c2ba828d050a04c40af84370d7a03a41c6838908ae40fc20983b10d1e3e5c31b85f90c0e21742548f07200201646ee468f8de201a454b8cb309f21b5c478438d871e04c4207815f0d7a19a434783db047e0ec4121828d050a10dc07486f1071a118c3028c73209e217465980511e0e2db473f468f8fd633521c7c40f051a0a14098815f0cca1af41c78227044a0b341d58b1d086e03a423180cd18e614dc34785c10b8e3cfa347c68f111b33a467e89f31a551a3e6c3868f1baa2a7476a438f8cca2c7414682850262103c0af84370d7a03a41c6838f08ae104c1d884f7196e004c33483aa89ef217427b84a99b3a12a472e44f790a213da42ecce9095234aa428c0571e0d13de74e89cf1b55104e35e8d652082177c1d884a90826085430389dd0c6d12a64e78a9d00623442209ce5d12d63b7a1c7c43701d2118c0668c730a6e0ec41c78343121a36721d8c5c90b823a4a1c7c38f07622a7469540cd8bbe1fac066427d84fa32da098c40f017a02dc05f815f086e03a43788289050a0a3407880f3071a04c433284130426178411f8f8511fa32cc6238051003a01a420484fb193612a47e2866909ee1814066841d20a205fa209c0e9081e057c05f8289050a0a3407880f3071a04c420947dd9bf6053c73447c588e6033227bcc3709ee16d43cace33029e3c0227bc4f70b92171c73f44f7986e13dc5d38e7e89ef1fbc01b8bb48827091c113898f0aea117422d840b163a104c5dd84f71aca22645bd468f9d6a16d2209c21112b504c6628843706220c0c121824512da15d422e845b0cd2102c58e87c502622eec27b41318bbe25b422e840b163a15d417780a70de218b43ca866113ba22b400f841307aa28c427c868f026228fc446885110aa1c1434847c59aca30dc4f68f311e7e1f748ab44f78f8a13dc00e84ba88272174209496b8bfa4002478d01911e225aa0afc66502bd2436486803d0062342a486ca9d1cb2341472b83df071d227632d88f08fd711cc231453f807e33da254c459075611e466743b199c62f5466e438f93da0e3c54e8e9b0c7e395a1c7cda70c7e36520afc40f0a5e057c81f8285051a0e3429484d707b20a2421b86bd01d21bc41c7839f073a0ffc27e84a901b6037406f8cb7113a43b4258810b022a1fac1d88f851966277c29f43b1848609147a983b089532764142828d071a0a2420784370d7a03a437880f503fe335c25489d508f211944868bbb0aea23c425d901b128a007463a8cb313bf17044ef89ff22b6347c68b8d291a420b4c31e846b155527fe6728d2719f227ce01c8a9c93bf277c4ff910c93bf17044f98031153a277c7604a9d8bfe020c83a80ac93e736fc4efc63d111728fc4458a7893ab18141d6898f0cc2091c1099092921b0a34142828901d21bc423c8465177615d425d88f1003a406c659853f8a7e352469c8d1d05a6224c50a453f921a016429f803100ea1ccc3e18fb9077211ac75b453f9b1636e46e48daf0a7e3792486cf0b1c76) (ReplayFast.packedGroup 6 0xcf48174f39865a0cbc0e686df06fd38c62618f38897f12fc71844db87120e2c29b435f86be136c3d88ab69f3b1a7c38186c49f27077437d4f8d8cf60b9a7c5c17106593e261b1835f05f13dc62248f008fbf00d4015c5c92221009e15082e705ca1ba43ef40218c021cfa00cc0270056008400c886c8efb19ec3be4f678b8e18647cf87ee96cf2d9c03b4b078ada07c43808501160e42042c846c18a4e1b0427e4f61839a0dfa7aec20106ae404a7aac1d7039e06fa7a6cf4d0992392a7a2c62908ed3d06150877a9e770a1c12e416d82da04ac0df4c5b8a32316a1d3d061074e06f279aca7d17fa272a78dc33b1fad3c4e1828c069e23388c78284c91e2530b665e8c2c97e30b7c5f84b6f96de23a273dc449087639ea77ec1151f1d3b7e37886e30d3910a607084288cc717242e385c11d05197632e86630b792bce38c8af29db3097412c860b06613b462248ed09dab113c2248dd89da310ec79b4ec38cf213e2760c401059d3ade06f80db086104f61c583c5027a13e425985bc9d6b00f474ec5c30bb228aa6fdcdfb059a0b247154dfb9cea0b2c6fd4793862e1e4c12a442988523dfa74dcda1031e37fa73fc4871339332e3148f9c998715ec23344e38d0a138a65ac543113932b61df8cd49953179c12187cb0479329e80685f2994318242a28432993b028c306825c992314c441946178f86185a645c65318ff150c25d42db8266448c16d4c7986723eda632c61d1ee23fd25f1c25901c22f8a631c1bf227a06ea62fc2451769314e88d8ed30ed6411a625c5b30975307e2c490709813037c7e483bf207e100c22c8f96935717f421d861c927b26ac49e47df83ae0cc226ac59109aa1f7c3f9432186723edc0b1832097df1ad46254bdd8d623fb25e4c3bf1f2d2ebe12c809b19692dfe1808ab895e70c2433d869c90d317244344a13913a0d72507c1f5212125f62e2821c9127224c4be4a0d9e023c442648e1e90d300ec6314865946e297417b894e8f1f0854579477d8e2e0c2c34e477b8cf60ba214bc2a305c908ae83e81ba830708ac3bd886918ca060c5d78091224a314c18b82cb1921060e3bd8c090076086c3b58f6d052e002c0c1877d01890a5e3bd8c09007644e41b5818310ca0a5a0c1c86918ca03141698c7f03060b0c64842978f1e03120c1c22b052e0a543bd8c0906d20db41b3831718a64024892825b193a2ebc2fc838517921724823803b20021dac3ba833b0306283a434c869057e2f72434c36b06d244ac65083870ef63024656803b2272031407f878f95b62dfa115c77b18120314105836906d60db43c78a1317ba024401f9139141a21a4115821b0ed61c7c07e80ff18ca44ac6504a138f1e0da41b38a2314260bc44a44a13858e31fa3c7c36906d6284a3bed16d04611dee06282bd18ca09146548b7f18fe176402b82d304621dec3c7877d17de0a6a3bec77d224a314c15e8c65062e0b24648477d818a32a42ec82bd18ca091463f82d316fe015c118877d04160dac5d791612272307c432872a983f0af46328bef81fa0b345ee4bed807206340584b618b922d848234bc986d240248928c9d088a2eba5e0c2f112b1224e1b78892972717fc30e4af593de15b459340d781ae2e4a081d073223d035e0818c1f0f0600cc06b805b02923a6c1228c8b029e01dc466c73d101a1dfa452c04d15e9040e02d88cd194e2e4c669876f1026040c452864b198523360818e7f0b0e162c21b8fd31199040e0818b92939f03b44e74725a13e1fba081c10301af16242c5805700b2035a081cbc1089e2f0474e8cc31792317c0418b8319960e1c3928bed020631e45f74e9d97820e14042872517da3a7263cc2bf18f11c9601d82090e4a1d147d54e9d885a2f0274dc05b07f62e4a73fd09907de2e4a5f6c0ff01fa31e45f68cca8a431714669906d0a412f5e5eb821e906315b40f888308fd3157c85247e38fd21f8a0bdc2b90f9505de0bd81769cbb0b2415e83309cb71b7c8424d1f8a5e14a41df8d1e9caf1f2c44e8f8e9c9f0ffc6b44d6388ee358c7bf4d1f9a3e11f271dc3bf0809374e3288653119d12e60be8d170972374a708c6af0da937760be8dd38d760cc26d4c5cd1ea1369e1f690989b0f16a42dd866a9ad317341d24d678c620f2423e48398dc61b8441c417782ee00b26b1c1d908ea154a694c47708f21bc468fc1df09f9347623b84790dd6428a68bc17d20b933e63ba821a8d6f0d541bf46b38d661adc2de4cd98c523dfa66ac0df08f9334602583aa999f1bc423984fc825f005c014812e9957011c0614c9b88120e923eac77519a51f363ea87cc991318542cc877e990f18a4639c7170c81318e2dc9046989f026406341b5836a429a623c0ed17c930f62e08726986f024c04c8f7e984b17643bf47d980ea1cf43ec4c1d87120e747a247d78fae20224f0c045036a2782608c68b07fa17da5fac5fd08352f9601880748c03176402b87b70c023db485c472f81f603e407e872e97c731d48378f7e97b70dac33d86fa9067028c419465980d219625eacf5504792f3e7688ed707d2349232cc5e707a5195e32c86570df52eee328864f0df52ed66448c8703d12e6e0fe8b8a972f1c641878b5690730efc41c81df08f92e2e337916696f7208434644e5826a14342724aed8522039431a8aec96af0d4c11647558eaa42825a9c2f71f79))) (q (q (ReplayFast.packedGroup 6 0x28042bc907a906b038c01647fd83f63f5a3f4cbe11ae50006000800b02491f8e8778b5f1a2d1da634f855b0ed21fc47ec47a984122b5a2fbc0b701e917d62fb85930be9062601981888cbb177c57f438b8fc60e2a00cc0190cb91ace00c86b282ef00640bb422b803208aa3bcc0191fa11d8e00c907c88270064209475d8032412a3adc01917a11b6e00c89a48a73006429c46a780323e12220c01908811a8e00c90ec8cdb0064871462f80323eea2dec0190c5d16de00c90288b6300647e345a980323da2214c0191ed500b600c802c869f00642de43218c92345218ec6790a4628b20edc1db1f250c6e2948408860f07e41bb42db80d232a2133c5bb04cd09362dd824c85630c147a0429782760a5a155c70f15a50a561a7898e851f18b42144269869a0ac2133c67f111d09961ec8c5c849b19fc15541ef81c63efa0b4c5c70c29056687a80bf13b103560b480d503de21c405f816901aa05640f7905f10e107be0b4849103930a3443d419781be3dfa0b4c1ef108209340e4816903f21e3c0678365042e084c0cb884910fa1c2417b83770f62072c099813510c6138c43b41c98392056438980d51f8621e2126c24d10d507be10b821502b239f40f78197111107be10b821502b239f40f7884e849b0a2c0e441ef8392085c10a81591cfa07bc384828b110907be1328217042a056473e8843039207bc126888084cb035410b821502b239f417782f71eba2212126c217042a056473e821309c6221c28f81f30e2603543d28b8b110907be28f8217042a056473e884303e6072417a828b110a0ddc80d87ae8393056406a90c30495065e3328158825f3e947e6826e81ab07bc06a885303e2085c10a81591cfa219c0b1878f06ca40b418b831b10d604bc424887d0e0e147c0cb82ef0602218c338901b05b609a43fe419782b2085c1088ff3059d035642981f1042e08540ac8e7d10ce058c0f7878f06ca084410980d51c9a39841338265032e21ec385904f10c60c1c14a4197842e08540ac8e7d10ce0844730831d0f1e084c726826504ce065c431875d0f1e0d9410b82130e1e3e943d887ab039619b43b441978f1e099413383650ec5035642981f1042e08540ac8e7d10ce058c0f7878f042609341908ea1063a0354147820310f6404c310870b05de41040cb878904de07242dd85a90b6e16c443a86911095065e3d4875b0fee1c2c0f88217042a056473e886702c6084c2488eaf032e1644438857510ea21e426187e881ab21ac3c78fa50f561e140748213051a21ec310826f01aa125c7838d1a86431e3c1b285bb0b5216dc2d882650d46218c144886b1f4a1ec419081ca8d471e3c1328289052b085c10984e310ee1e3c1b285bb0b5216dc2d8886b1f4a1ec40e581351095093642981f1042e08540ac8e7d10ce058c0f7878f049a009400b884101860a5431c86a70db61a8c6db46db8f1e099c42080cf06ca0c7436d88630ec7413c387875d851621aa36dc78f06ca085c10984e310ee0a2c435870f1f4a0c2c3d588a710f91a9e31c8017004a030c420885304263694351c0a916c10c86099884a83df07bc144828b052b2104103c49d10f507be1038217042a056473e878f052a0a34435883f10a621ec81683210c4207bc63c4295842e08540ac8e7d0f1e21ac4298841205a058c0678fa50db61eaa125c78f04c60a42103c217042a056473e886683df1eac35386a30f0a09b406a80d1042a084472a82171d76084c74c82071d9e348c2ec85c5006a1d8c2d0872b0ef20a5485c415990c2085c108886b10fe1c0c63d815910a607bc55b87ad1006092c1678119203e21e40be88670d42058c3ae887484972adc3d881ef0fee0c44424883510f90566430887f18f621ac381815905de0dc43d783030622218c424887d2036146443a41599f16219c430887f18f621ac381883f0f1e085c1088213042a0b3c08c88491b0e07d47c6837510c61ebc17881330ea63b9c7318ea31d7a056414a824b15b700d456d4f8b842e08547c54c7b90d6085c10a8c7b067e0cb40b888528617085c109830b1f1940be3e788ac98f740bc435466d8cda31ea453c66f0ed11e36326878d04c121860978d86860f085c1098307108f0b9c17286e1108b073c1bf412f972e085c108830f025e0b3a3c7c861050a21143c78487050e211a3c7c78f050e229a827c31d05ae0b647b950418ace21d281cc511180140d63898640908b21843c7849d090a2112817c33b10cd40b6429833910cd40ae00b85a907551e3e07286350f1d1f8e3f1902aa03f15847ce4ff39eba04ba0bec17d1fe5313620e90ac8f4b0c045ab431f83d60c7c2b687a5189a1fdc0a98fd89ec31ba437083471ec20cc280dc67116f540662738a96a02b0cc419690038c1624c2800c0190e2e40d27dbc50b1f6d3fd634986970df5356624e849111bd19de33b85e887c30f6c1f583f907c235627f9c217042a1aec19a4ff1907220ea3aac7551a960fa478f475587be0f746ab44db93b206ea1c4c1f50eaa12b200cc38909b600621c5c67507151e6e3cd876c9dbb0fd476e4fdf8e321c5c1484fd98e0216421a4c34904592d9e01b8b669fa7047c67f4c598ce231627e2c67105e61a3262cc2f518b13c6e35081fd1e350e2e251813887130e241c5840489571c1c2554fb7826a12b263ec1f718f93ec638d8b569f57) (ReplayFast.packedGroup 6 0x7742c381290b96426421b857d0afe1b4c0c081bb00ba1bb40a781f315c104a6003816717be053c09440d187f2001c0b381570251001e0b382ef000e1b942c486f303c6034460d41e3800e2dac0b3808b01ae079c0ea858b03c6053c1cc88ab227a26d46078b9f01ea25c460943998732016a0f1c0071796001c5b581670116035c08c842d173e44f41f88c0b086e00820b3c16703c61a6c80b8166882b26d44348b88849f093c40d43fd957631121f8c08b01ae161c56e43999816170c1fa87eb1706305a106c05d0116035c89e800707322e2464f8c1307de172c02d8149041a334c84c88290eda12545c8405d8116035c2c3858b00b90e6604580d7227a016c003839916d6302c01b83ef0872170c1cb87b90e46001c5b581490efd0e661c384391b4d0e1e0a48b8119a61db416ac7230efd059e16a838702ce32945c78007183600d404580d70b0e162c1cc83f1177e03b44348cc108ae10bc03e912687e30e1c0b38ca5011644f406b43998116035c227913d177d059e5ce8b8f000e306c1c885cb08060ebc0b3863f213203b41cc8bbe870f001c60d8b8f173a0e1c02d43998b0e162c20a43878b1605241068cd30b8a20a43b680e90e4617c431c890085ab078c188888683c7079c0f186e50b1207540ee86f305aa0f6429a8bb507031a7487042d583aa078c16a8b79000e300c0f381dd070222045da8387190204641cc805a870f022c06b88ab227a016c6418bab01da25a21c0c3810e6a1db44364381806a12dc65889b085ab001c6018b7903ce078c2c481d503ba0b545da83810a5104a602d81290c46334a1c0c687006a022c06b805b085a05245d58c45227a0fd464042d58dca162437984ff01a31a744d1400780b609143c182cd0732022c06b8b830dee079c37281d507e2001c6428c81227a1b745d54007848a0b343c1839905aa001c1f8820d00662e0c0a780770e663db42a082d301a20af463840d18f06053c106803300ee1ce43a685db0b82034216ac58907b22294293838081a303fc1c3814f000e0834019820b0292022c03b87330e721cf47b6871f0e9a1e7440685410c8e03440908f890be60b540b086890ebd0fc61228783059a0e64003820b0292022c06b8b8317022e344da88a5070e2e241ec85c10c7a17f42f882bd100a30d45ba4399800e05245c185890082170c1fe8b8d07e21324293852907b20e621fec5c3008205242c4820d07ea0ff43a885290d0e401c405873b0f7e01dc40c814f099232123a8c1e703c607540ee8bb51992180465743f180822de45c68b8f07e21d442ed472f97de0d3a0f9c0fd01fe10fc0f946ed97be10fc5f346b780fa0972346c4532131188e7d984b687331a1c84d839887fb016c1fe820d0292162429d818913ae329a25bc03519750ed607e8124872b0c5c3c64381994a0ff45c041f38b12161c6368abd197d022e43f887d110e022c0f181e703aa07745da8885011621f41da84b710f6188c37281d50b0e1ada045c87d076a04a4105805b02921bb425b885f086e0bbc5d2886b194a2d745c783811032170c02b8037072a1edc3dc91371eda1c8c0f985410c8e17c40998671019e1c14606868d0e5e209440f871f03961e140458fea90d721f41da86ed081621aa443c58913450ed625b862307691bb602d86ed025122060a8815316f11bb644086ed0a76078c43f81d5110a079c0ee8887171e306c0a78c5e910f21ec2c486651345221625b862312f522062e6887b0dee079c0ea858b110a0eac0249035110203d43e4488587b222061148219048e1714376853b10fe12dc5c18881199203fc10782c30322324a440c6ed0a7605242c489d710ed1ade17b86b713651bb643d85550dda1b94558487fa02e21f6332887a896f188c2c3805b096e18f4502402180b60084094487b8c4621f443d8a0290fb155c2c385670aca282243dc6230b0e15b44fe4879890e2b5243bc03f188921b6669805a90d7162428d89848c47188c436858706b221ca311c58710d629aa097c623025d21ae2ad886b14e121d6538855b14d521ce2b2855714ed21b6436855503ba217c87a858b10e6155c2ad8b3b090e24b2439c5870b1621c424388d090e3249c2b2893290db155437686e50da9217e42f886b089a161c431486b8aaa1bb437290bc90cf2cb42ab8b2290c7218c2b28557165d218643089f50ab627c2431cb270ab62c82430c55d0ada2cba42fc44d0b0e217c2b3893a90bf27c42ab89ee841b015c02c820c90b700448b148578a2240920bdc2c302f504e633a8138908b0c047b088c505d21b7c42248558e3221143bd48498cce197c1a748419082257c28f8a9290831444289896086bf2bdc28f8980849706b430f4207855a0ae454f41f988b62e12014c0d500520d543c7884904c642341484029805221fa0bec41d02f900a6014884082fb15dc232402980520a2c10340298052159443a402984962184424802902fa15dc857883b109105f6435887903f21c0c06a833706ea1eb44018f9c8053212431480d5066e00a442a901d093213fc42b8c731fe2217c284885a8053035435e835b02fa07ec3c780cf066e00a400f8025002e21ac43c901d093213fc1af886d1fe221da430c49310e10f561ea8536909f391c7218e3490970de4148484990e6121c420484393da27ca3b3c0670ecd20fe100835702e6)) (q (ReplayFast.packedGroup 6 0x117a58acb15090e243a260c4c11c2e130c77f4b2f889a2cba4c4c28d0052262259dc44d1e79130626084cf1c3910d621a8462966b0ba462a85a8965f11247814b2b82220522593c2a9065d1e463c890731f511a8e06a86a295eb114c69e49f5854e0cb24c8c42909f126262db896e92ff433457a85650ace27d2283c97f0a0e14744c8497f931225fa592c2f714c92c8658d8f5e922f245c0b34b1f9e6a290256ecadd129525764a5895d17fa24da36ac7130da92b260228ac8963702d405d802c95ff2a0c5504ad395a6252a57bca3714be2ff44df49ff82821de2287c50f13fd29f64e5833f14f928ce19c8a3295cf1bac36a4add92ba0cec4a44ad9825604b40164ad78e121c0c53e4ad392ba0cfc49b4a5383fe02fc07a4a4b94a60cfc4de49559496141c28e8954959b354c1fd8f2c86e31c241b84abd8892113c6e54a4b929a142c5254abb873a1012558c75d05d50e4e2e383930c3116b63b185ac955b1894313884883bb03140ee4aa7929e297c51b905714ad15162a2857c954329044a58a43166a28ea54dcd4b1de2053c71243c5878a0f1c43d4a9983ae02942d449699de634ec73189691df5279e2b689e694ef02fc368c9d90da1248627f840912411d763ae903e87670ecc3354a6b90c214a2523c529081528ae0208d7c8d031a042f449018d0224023d0c7130c821bac3d0496183662582504c6e70df219023bbc557141115062ec87770a81280e50183fb07de3c12502c429009221824b9c6e112e5280e69e83ed1a9123ce4798b2493fb214475649f38b560f5a19ac35b05420cd24f8c43b1bc9259e0ea8c3a92c30adc4b045ad8dba0d6a2d1c44f12cd151e2d185ad0cd510d621a854708cd27be0508177086927b61fd8d0c936b0f8c1f28d149363180c047846b22a61f424c4c50b15cd25de305816692cf11ac3e6c4110f9a127a1e8c00707a205224b2c96713122594179897492cf2a6417882f715411a9e59586a712ce25da353c6a7163d22260a9815719e12216444888492df183c1a742af855e0d6a09ec96f027a2ad24d2c3350d6a229a4c7c6850b11261677e87ca9303301c5d048318dd2260220ac83108290abe15783348ef302d43bc43278c160c9a4c0c60f10f925ee38c858681970ff406549718c3e025c1a68258864f0c9c12d4961866a0d6a49dc4211efd24ce27685288da307fc0de46cb8d961b42496c44703a2308c2d58398924f03341ad492590c20522491c5ad2021248627f8e80922f307c340834e92030f142f448d1890e2b3245ac04716a121c643885570ab624b2455c1f71169229e35c834e911f121448d48899ffe336c0a98ce8910f079c80846d18da2059a442cfff19bd1a9e35382f5153522060dc861e90ff43045de4129806604a243ec6830cfe0d3a43dc6b310ef05dc2a8486d89da40ea34ccfcf0d31182630481668d33124c49046958d2a1a640b34831864a0522417c83107bf055c41743dd979e0f7476e8d2687bb0f741ef8d2e8fb321b43ec8d5690db1f641f28f228fb30f8c1fd8d4c8eab1d543ec8f1890d704ac3514861880a13bc205485f812e405412c4845812a030a418ccf502a6354a417c14f1c55209669d8b4d1ded207e695814f1c19206e11480c5029216a41cc472f81aa089c397481983b207440df47e38fc6342c1fd8e828fc70fb41f78d1483d3025c0f490a68fbb025c30690090fc610d21f4c3e916f907a604b81e3034e01940f447d99e460fd46a6478d9ce211ac73743d189de0f423c1c5c314551b6602b85d9193114f6084802c89c303cc078814889bf1fd43f887e50fce137c27086d9038e14f23b3c5c90b8236823afc75f18511d9656c82f115591d7e1328487148d1d4605b802c8e7b17f45b046fb8bfa2f1237bc6c30b291bce2ff8c648ddb126449246e58d66154236ec17902ea00b2353c2f105ee2a9a1c0c381192d197635180f48caf2a7c44e464785420d1c422462f84e23272311c06500c20522309c3f510b917ce02c83e9029e00cc03b45e5833605222edc6291efe11ec61140d781ae163a2e5c09f0291167e350833d1061162e5278a450c26294a2c4c3030d4d10be218842f0c12153a2c3c6790a461a7229dc53b0b0e055c0a88dee8b0f341c0a98cee8a771f7468845358b920872003c0070ecd12de003865c892b001c7fa4439800e30b2216c00717e110560038bae87fb001c65e43f1800e195a1d9c00717750e660038bd4870f001c5ed4381800e167a106c0070ec907ce00390ca83d3001c31741e7800e435a0f1c007105d077600385e483ab001c7ba4167800e1bea0a4c00703d104a61f2846b00b21f6424f400d800e1d9c1e94005801a001405640d7a1aa2182068c5990831022e2ce859b083200241dd405d85ee2e6a02dc9231636121c48b4021a08e00ec88c40078042016c003820d16c601743468b8080bb0084003808b082a035a02dc3d90a6a0f64010816705de1b942c486f307022e3a010c00702ce034402e8129023200841f8842d029211245d84021886e001c0b380d100ba04a402d8021070d0526010842d176104a604580d7006a012c4da913d0b9a0eac1ec81dd00b605241fe405d81a2001c04580d70252017489e83b308ae07540eeccc110d22efa0eac007202e016c29d8687029221da094c58907b2149c5ce405d8116035c0b3800703aa) (q (ReplayFast.packedGroup 6 0x129c050841505162262253c8f917a9105605088f90c72129c2978414894f028447c84a70a5e3e52253c0a111f2091c023852f051a18e46a28ea71e023c5c36a80370bb202645ef878288eb112459d44479f3e0e5a21ac1df15310a3e1e1828f0a710df646d88eb05ee22c20f1c14f0fd5035e1438c9c8143028416482468143078c146840b12e610141458287048e035c050837d0b5e10d44408475182510d6534839394aa121c46f437d8142101420583d9051a10dc23385290af62ae443083c7077e2d7444985551cb643241238a0911f20a340148639131a2b741128763029206ac1c9837d0b1e111a1bec8d711d6316447640a1880a102c2d7840b11f20284389837d086a129c2c28b4e894f1a9c23acab90a5110d65348af686fb0a34102840512e6282420588f908ce155421a8475000e2d741be447583ae0bac4494435851a163c1f3ca39090e236a050c28d040a091c4b98a0911f219043128475014210d45a78a9d07ce2e0c60b809d124910d614680290d4e089c17382a50b6d0286320862508c6129c0508434894f1014504828d182e001c4308b5d029111d6320893914d22d7c146802915ee2c7c11384670e0e16dc2aa86b51445035e1238287051610144b9840b03c6327454e846301ae11d444085af094d220635386a505ce0bac11282bb1805129e3898c9d08c62a745138f5b057623e414681c30aaa163c46840d7880a102c2d781e3050e32742318a9d051610144b988f901ae1a9c55c86a5004e129c1eb40d7850e3274123828d08ea1c4c51385851fd2035c4684475850e396c5048641096e189413a8c75013e1cba1beca6b0291078e1468247008e078c5cc828b11ea0a1c5048e5b080a0df4440800707fa052421c80c708ea117a440ca6b08150df614688f5008e2e642028007037222046558c0f004621840a28ccb206a0cd20f1c1e30516102c1be8529051a2ae460dc6a71827124c459437d881614a42028a090816091c023828b051a00a443083c709ce0df460787630172306c01641e383c6291a1c9cc130bfe0e4c7828d3d1d4a17042ec861920c61dfa609cec91d7e304c74b4a238b1e16444dd8a4320b2288a609c37b1d39078e123828b050e078a36acf171a8a3a9c7808f0d006e176421f878283c7011c14680290816282472d840510c20f1c27383bf181e1d8c0f18439116a304c0d790c90daa289a0f1c28d0052011c5048c0f0ec62d7405c802d03c6306e15e8116981f08146074c178c8210140038cca931b34ec7788dbb125a3af245cc98d117105a67cf816888e3171c2388fe691f313fc47c8b1d145a19e44aa4c1394d226a40238c4e981f0ff465548f989fe102a479c8f30a2614444cb43f187e212d2468c8f911a13036481848715e1302e2ff87de97a72f4c10f479b9ee21e6a4d4c4491351300e0e7822a8f373c0484c8e6885ff0bfc3cd821e879f19641e74bf18b9a44c25f3c5ff16c12f86873895897bf10dc0634bcb979623aa3a8c0bd0ea12f6e391863d0be922a6603903a879f2ae41e788a90bc60baa5eacbd51af20fb46ae4bd587f60fbc79f44159a8a3c5c78083f5187e3a9c78b8dc51d6a3c021bec045064e04ac05c802c86f700dc0208cf2864f30ec3ff8107020a138485341e186fa0dec19381e118ea3d8c0b382e308292f4608682ac979f0e7c05e804e9797121c5324bc5877e268a5dfc41f08bd2ef604b827584ea32da5ddc441032d2ed638c822c9367080c38c837e909f110423b47779366159c2b28776897f390c42784cd097d213e7218e31109d2ec67198e41098a391a33bc67710912afe2c78abe975f155c2b28b0c969f11245a748f9892611fc47c4b4f889a113c6eb4b178c8220ec66349fb8b8a17644fd487990f223ea553c485162d289e5138a5f169e2a9a2eec7c30bb9269e31e89a6975718f4741433f94e228ec19f89c2974b0f0420f834e888f121c51c41b183ae111a0d2c1b1034a0522531c48314c52e7e0bb8552917722ec24e8e7e8a9f1acc2a74b9d8c1e21225cdc1ad034205225c8c34d18c520c63788830971f284c2944b2b88fe298a086c10d1655267648085b082ff108c0bf4993932616cc63f46098c0a10ca00cc0190b011816302860891fb23f4635848313392e3622b8f6e9717110466a4b199f9e24542438b1891e3277447848bb9186121445d46958c16181c34a4b6396c6238a4cac8b9093a26525c4c44f0876378a5bec04316f9292e5258a34970b37a40c68e469707331c65081668af315e40e143298652451c1564b818f9632d41ae40af8d86064c057461ba0de430430d49eb8ace15944f54a2b807a28aa5bec03b007e360a5bccc3114e12dae6ac8a5a96c712745364b23a0de118a4fcc90f093a2c8a469c9f9090e234a593c44108f92986471848714c1111e0e781ba83d3111c0f446fd8dfa2daa496c45316c508ae06a822a8a0707d4281427b84f624b242bc5c9172517de3848fc4840f195410340db81b617da36dc6850db51ad635a8b26906f07c441b48558e0e215a184c30910a92dd614680288a87150c22b85a50866008c2d384ba83bb08a40ee4725806e1c925b5c2f518b52d8e2ff8f668a07140c5c5442d86d610b202ec50d00b919b662a866c96bf0354209498d890e2632468c8d111ed29f653e8a4096bb43dc07341f3a22632740f98b4d835e) (ReplayFast.packedGroup 6 0x12144df89c103f6037c2ab8f65138d140649b869f0a02272234fc28d0c5216ba280c49d118e0a344e48cbb090a34344e089bf01be0a244dd85011396147c17b805d0b1e27141df8beb1a2d140614689c9090a2704316863110a6212226fc9bd1976126466d41fb9a1a26fc0fd841d138e140469389c90e1612744638cd5195a24dc1d789c503ee142c2c884df0946270a280cd0d137e10744e3841f10a60e7c22b84591386282c00e850107fe11f466a90c113de308c463849d139231cc81a883b1396273438d869f13761ff478d833713ea26e2280c9c3126e144c6f48d771e9e03b431e8cf083f7065c23b88c7075e07ec24c849d137a27241df8d27138a0ffc4e190350a0227347ec87f50fca416c4db893709ca1df44e54d27851a231c24c8937137a0a342d78405077e271414685af0c520a2c4dd8c7300ba272a230c5550c52214c68b841d08c242b40b7839d0d65345e4e3855713853436248849319e3272466dc28d118d09562ff825494572df45154ccb947e0a345e0cbc1143d2b9e3718ae688a313442284cc9806a43ca277c23f0141019e277806695d72e84575823c998f293c24e88dc822f076408b4cc183da02a40ca4cbf9472121451f4cbd817e0c9a19cc33911212d9612e82590c162d9264fc60b04b91a8e0ff81c1025604b43514b79993e2de45224b85997a437c5c24cbd9c5637340c78f2a997726f424b89c8996f217c0b89112996b025c8474caf851a327c5228ca9851a2de62488a4e95ff02fc6534aa195fe2a846428b7893e70f1c4f94ca783fe136a64fc48b195128a62428a29147240c44e047c58eda1c8c7cd45df8bbe1f124f1cc9f194e278a64fcca9091a327a654c49714b5329e2b58a44828b0efc4ef406780ce05122c5c3eb0b15329631e86d8993f27242b88a6c9893312451f4339890a0ce24f9c4291f21037606e80df13e63ada64cc5291f4214ba521c28d17c113ae2758886941b44ec52142318bb208c2351c1b70d4606aa260c4c11419325e31e8e9289c7138c87583d6992702145fa4a1394261f2a642c5670aca273263ac069048d0cae1ec8c7483b7076c19584a69907084c034802c990326844ee4c7f8cbe199c2204b5f8b9a334219cca3913820ce451449e996be13f24f1c9e90922278a63dd00d00f131e642c8d73149531d61238a970a6d1146228910e98e331c469c83ed1a6931c61fd83ef1dd531b61468c6c98df096412d801b13e531b67ed83b09713063471f4b5b850a32721cac5ff07292cae21d88ac93bf277c2488b2a962b0524086809e8a9b07f42a6411783be045c41a48f78b1e23da51eca3d148641344dd4a158b1e2852480c62712011fb63f688ec8ba7174c1eb48ab877e213a450c8a1162915360fd88aa885f10bc2a640e78126039a5aac8e3118e235c47688eb18de22c24bcd0991c6913de27b897883bb077411e49dd87fe11e248dc54722622c7a450c47f0926246a107c0ff098e083a42dc5590ad22d523b2c30b10910e061c0885a897f22843b243b193ba0ec2194c4ff097d027e04f8328911f11345c4450385ee140a3d1c0e32115181e05c87a2879318c41e4427b83b209ea13fc60704fd14f610b853c83930724014413d8b4e04f240dc213103516d61f785b485bb0b7424e888e94170f0c49d4a0796b6282c2ad8a0696df3c3c7848ec713623aa2450c2f711410f0e1e1899691a730145b748cb91a612744654c6b98ba064c0c88d7e9197232c4694c65916612744454281846e0a02059c0b303be40da62fce3b0a512d6e2b6855d16b5317670a8ef9031e36ea62dc7cb0a51315624e88c6988b4594064907905592dae5b58493092223a261fc233052109fe13f8c22987708cc55c4b5f8dc22d7a0f7c239027e07ba61cc23d048d1d6e43e875a986b377c6f68d9f0a4233aa618c4051742091a616cacd07ee0fe46ab4c299e423c9476689b11d5d05be1e0863108ed02960b780a4983f20d460bc4411efd23fe39488fe97ab196423d8bd493df076423e89ee932f20d423e451d82ee2c7a28dc51b0a3a265a49dc02d106a24ea04dc09b00c7018c0734c13831e064c717422b840208aa47fc8ff09223d5a57ec037008233ba478cafd16050ec6478849107612f5654b8f8f17412c66273903a8d331a6458c41bb83b207440dd43eb87d62f52594cb11090a2be241ac0e110692bae030847c91ff1ca447f8aea954f2a9c5944c0f831a37fa465c48511950f261e4868087d70fe41f583f71ac106ae0d5819f02910fc627383f0980706346f6499d8dd626725efc0ed1b252e0e73b90991e392bf62ad8afc96e305cc2a64b5f8dd21bc437a89168caf195c8954b5d9cee37c40c78d9294cf299c51c833b145106be11480c5035e068c3118b3b835e068c21c4447888e186258fc6b30aa519063898b5f0c812bde24389e490572abc415834e95eb109c2bf4aad808200dc67a4a9d850e24c254cc5670b1d172e04d85ca94d7165452acfaf0a69288e00a8b709433327468b498d946e253c4df8a5f14ae0dcc52e497787820f2429347f98ff222c2492ca3705e2286247ccaf9090e242a050c0a111eb0a340148881955a31ca3fcd14911b51fae61c894c8b5f231c24389c0828305042d746d583f63f62015c5ff005505a60b487f88b5f038c7e044a7a24a25dc1db441595ea337a050c0a10a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b47138e0308a613de1ff89ee895b36dc836904687eb17f421d87de87bf0db471285d1009a3dec717836d1c4a33d41fa83d907be0ffc71380591666201440587c30e7617ac7148459188e36021efc63d06da38941228e1519ea17041fa83d91c560f7c608880b0e7601e40768d8108ba163471643f586da2294712436d99ea0db401b8fe707ea37c4717823f1c0618047c144539c56090c70a863d18210fd62e381d30ee61efc1d8c4490fb50db61fa8e2e86d7331c24b88e886d3035433d8027118a08ec333865f114d0b16317824681eb01d4146814901ea1ed404b8cb50b56206c1cc8049017a050c5fb83b0812326146414075812201d42e688c105890d9e66885a72201031650784ac80eb44141b3824506d22da40628c210bb22f34488805707b203a4466807486cf0b1404886f906d60d9c1b6845314124414445869d090a11640cb84bf897e13dc4cf469d86d60d9c3538c1b09220a34445445396ee2f345ec8033191a0f64062910501d21704652436d81220b1406282290df21b9c37a869d07fe17342f48f510dde1be484a912517390da65e683d9018a44140748afb06d203142ec85c50f8a08821b4c85117290b167e591048307115c162409181220b24062809104520b0c12340918f3e024412284ef22060d9c1b5818316ee18f44df418381d203140c185c300ae0fd42248b6c812302443cf818306d20db422985f90bfe096c5fc83ed0d19114e0c18453007a1e7c280c5c30a011e7e0c1836906da0d9c64a879f0b8e2ec46108043043e1dbc4098bdd0c3a1af40488a27014e020c5918c6097bb060c22980909763060c06284ef172a440c2dac05701d216d2048cbcd0121048607e81209747139c8a6462b8e2e18aa0a6c83508f1051e0a681471ee52e462848a3093ff3c7c22e8f2e8f2318f40768790938f204c3918c8893270fd474e48e1812e2e4442f8113097521fe43f8191031e374243fcc031e5d01ae0358538871b0e341fd8e0c9067402464e8ddd10fd1bce4198ddd20110c5e18b86f28fb70fbc3f7461b816a066c2d484e08a8701645d14395889e05ae21b816b010e36820b5c9ed086e11346f6816b1bce0b162a18f7b002600544c9416b93e2362c4f68437058a37ac2618ced007e05ac10d42c599da128401f85c90432393c6f08059138e37241618dd1056636e44708395062a186c6da416b81fe1dac3b987db0e9e0b140a78dc905860acc6e88db9072a05ac6488db493e310dc82143958b920e521c9c9df051a0e4a4f6c43b1da227b4226913d1e9127b622789f0827b16cc09e485b861627b22b0c0d513fd0f0e2e48560803f007c1e144558ac6216a057c455015d2e4664f9088936b15944da4a2b86962f724fac391145504460ba89f4813f044404f45e5808a030c0d38bcd0bc9111e2e384468ef307fc3bc45bb82e22e4209ec5bb02791da63808768878700441e14327979a0c9a194c329176132166c890991b7931ae20e819688470d3c211898893db19ec2c449b583ee144c7ec4321864226d44f643e387c63c2c1f28d4887c70f8c1fd8d3e961f2c3c56082f711f931766358c5d1b8e06347104b29851223fa531c49714c5120e2418b28968f199c1d544838906125c5a34a7183f632142b68a709c1b34041f68cf69bc718f43ef4987916e12744c34dd781da37aa6e5c3f907ee352237dcff91dbe183a2eec035043e18fc3b584890bb915862228085208e1bec2fe84450efa15848074ba3810a00c407680d1174536de1fd8d349b4f30dc34c4d83888a1e42392cb6d00121c926b9d0731f4d35660ab8cc89a6b171431e844f1f022d8212aced304a934ae07683f91051349e314820c9a2f03b45d94d0d9d363a5228ec01301321472678c8df0932291266dc1d903a206f2665c1c303f503467be87c300b211ac06883ba9977194c2754c55885227a261ed03b05cd2f3616682c7179923866d08db904c2379a1c9c393092611fc4704c27888a3ea4042912084ff11dc13f8478984709c41234bd38e2a2e125d6cf151c8e053c6bb49b7821a2f444db82df07f924f6146893d176e0bdc5984b8584060dfa5acc4371edd05de0bb84ba95c318f47354a4b8c7a3c124ffc6dd201521f6334887c8c8b411c3b987470ed63df401d85fd010a106c80780b10a621912036c5c90076020c3b7821e8017002c0368ae093df17344604435886a20c417549cd85b62a5a3ebcc3d029e1f5a4e5cb1b0ffd27260c681fa824713340c881228faf3ecc03c437985220de412347d58faa203224fc7d7093d271e1f28b72860b0c143bd49c581da3f8c5ac8be48f031e0403b49c381da3292277c24509dd2706122823f010e02823c0c3d9114917be2e3844907de111a1d4d04716c21db42cc85ee867b11641d4408381061e043a28813200a02c419e8b92937f0a3466549bd89fe395c4d149bb9bde39942648e66937314bc58e8e691c3e3c042288f1492df16c44b749b7805a08e41564471889211c249bcb1d1f45231e2e48bd2846b08d41484853852209de13b82468ffb03544ff8f5e8efb00ec61382228d3f0b8411e41c1837a0b040e045af83862e140fd45018c7a0fb422344df87f62eb2230c8592016292a0fdc1fb13921a7c62a41fb851a140442984df1a1a349c2d789bf073e07ec843893b1446118234fc4df13860a344e485011a1a) (ReplayFast.packedGroup 6 0x3d7c0e182bf05d104fe1ac813f02b219041778f5d187e09045768698827f0d6406a815905de04fc17581a3033e40fc17241a3834602ec05a85a90731067e1778159027e03341ac823f059e1b1c366819f02ce0b8c30443818d8e1b340b342eb82b20d6406a82ef027e0a8c17581ff06b20afc26d42eb834602ec05a8b1b0b520e0209fc35901aa07fc0b690770cc2328c09f82eb05d20afc0e1881901761a5209fc0d5027e2c820acc2ef1eba1d841ac86a70af623240ac829091930bbc7ae8761050a3192353c2ef1eba1d8444584910d4d1d861778f5d051a306c38990be833306643b0412f819e04ba073c1dd048d018603080e6916b0a34014893a86af23ac1ab88d68a7f00d429f45b78c5210746b184e71e89150e0768dc687870f942a1406580c20192156cce91ad634441e18d7685032bdc46440b386b219a4059421789fe247c58e40b38caa085c05985b7206902ce4d3828101660afc0e1428184021c54159837e816702cc15e8291116a1164156829115ce195410b82bf10320a044b748b581660a4415e8655042e117c15f82b3103222d48048281069e107c46948b5984641e2059c0b320f228ac45a8291055b09c489f40b3a0ee195415f8f550166025c5a88259002a09c415682b305d502ce57390770caa0acc7ae80b31889269e2bd8b6a898303c4260499f851a00a42db478f9ede00548a645bd84c61e3c2de498583b206ec36981bc92cf1b3c364816691a3143c2c388429173198433484408ce314f459a436b86d61264663405b91a2016c17b88b886af1c1c458851f03ee04cc17a8985133e1fd4518867111da0d5c0fd869111c50d5e38a83571f86239c2ab88e28ce319c44b3499f8ce20bd4383851f16f5261628f88db12d6236c3d78b5292d720842fb4967923a238a4afc75f051a25aa48bc9eb13ce2c0a488c49506b523be1ff906891c30d547f6436787fe0d9a091c1510245173e06f84c1212d019603282390b9d21062278cde8c1734f484c8d0685270c4c5da405d80ba0a4c477849d090e2a446438a8a80bb2444305891111c221044af891715260a4c4778493090e2a245458629206a01742c78a95151a156c1df8a8f083a3d1248bc9111526257c17b860a92232a44149849d11dd23865438293093223ba305c28b15090a4e14282928957182c13d431f943a0bc44a9429389560a34548829309222a22149c911150e0a34548895f11c21e3c48b82ef05e229fc33d86650eba0ba454a82b105262a0418f848513a24194545491791c20a34548870d12be07d41bb87af0ea6245c546850b1f6e163c08c855514ee27445fe86651529245e1468a910a4630242428a8a895723841468a910e1a257c0fa8a9305ee245c4b383770f621fdc420805d090a2a3454580df20ca0efc5f589d109562a3a4b3ca89051a12445484917950e24461468497152123861448285150923362e48ff7043d229e13c8290910f31740fd48279026192a319c63319b91ff614082908fbb334c7294633831e344a140c633050102ce148830301651de63148c4c89db13b4295461b9b42303c73c407580ea186a37cc07517a11b2e03a8cba897b01d425e46a380ea349a34ac075136d172e03a85ca83c301d40f0467780ea32f2311c0750ff9182603a86a28c0b01d44b344eb80ea13aa2e7c075162906ae03a81aa8a9701d459d44e180ea1822086c0750219069603a81a4898301d43bc44b780ea1a52253c075110d125603a8b9a887301d430243fd80ea245a1d9c07507650fc603a86ca819701d406543d180ea188a1c0c07507010e6603a84e0801b01d4006400780ea001a1c3c075096d09ee03a8494841b01d421c41f380ea0ff20f3c0750419076e03a81e683ab01d40ea416780ea059a0a4c075029103d603a819b15b2069c003409f80ea025c37c81db1846091c49882590b5603d41b4823d00ca027c0b881f30701027e49885ab064e0ca404f82ce83e701d437c81db1846025c12c82752006125449885ab0b4a091c07a836917420c9411e806504f607ca192c409118103d649885ab012e09648018275064a0d34194838705623f7c0e781df01e90ca603a823d073203cc45f41db8a96076c20581db0a960fac2778097198e25ac14280f1211d085619484c1029e35c20edc0750a9608fc04b8275057a0b2437c8215092a1a5c349860b2006129c0ed8849207a0a146ee85e918d222d41f885cf00ea25dc3ee8b4d07a1173e03a809704ea1be424a9003050a1a4c11f82150c1621242f4854b09de0f04469454b80ea173c11f809704ea1be410a88c10a9612541ff860b0ced152e2e780471ea2230489e86f90cbe08547fc8409104e0f142a548278df244f42e780471ef6025c13a8c7307220af432f82cd0592209c76c8b6511c2075c30f90dd1d860a2445389ff134e3caa453c33f15a6144c5d648278df2173c04b827518e63d44142847b11a51f160b88e5c8f3f085412e823710911be604b854715660edc12e8c23044a0b243978171104d1bd61ff845e84bf2acc12f46ef83f628cc50646e783d62fea28dc6610cd20d3a1c7c51b071d1a765d28c168c031d8c63145a7862a2d02229cba11f1e40ea1eac3d907a909fe8608c9d04fd0db61b68e2e87bf1164627436d87be37c467a8cd307be33d46f884ad1b020fec31e85c906da38943b687231666)) (q (ReplayFast.packedGroup 6 0x32445f853f086e211430f84ef047e11744b98e5b21660ccc37785ef07560f641ff90dd18510eae2e880470755177669d8ef51d7a177477d45ef848a0a3451690dd1df23cac4de819e8bbb180c7794419814e1062222c4450ef9056628281588b9f07444c2453f8c5222d2207c5c91f4d0096012840e83c309c40f0413d8cfa04f210ac9f5042913ce43684f2803f010c29f401d803a007a2c5ca6f1541108e5ba842287cb0f942ee4569888a191228ec01113e513ae19b8c78897b361c48d447581aa21f2068c3e501a1103e00d851c87b700dc2f743a78c122d220e3c1df0d95065615082e4827704ec7258e37098a391209dcadf09a23d3203dc1c7051a065460a85550f3605cc3e2807b19aa04ec207889b112e15bc44a413b83fe001c2aa83a7051a173c293858a80f715542c68195038e1e6c3e2817303fe0e9c60a84bd0dd618c4467905300f604ec257852708ea0f6c2b4413b83fe305406f84bd0aaa13ac25386230286305409d90968f8b05cc60a84bd03fe037c50081db0f8a2b1c66a8ae71ba613ac2538143027631b23e2c4f5124601ea3cdc1c7051a278a0e3cc1511fe18a481a81c70932124c2b4caef0aca2b920e3c1c70ad2122c48541c7923215944874195838e0a340ca848b092e219a0e3c195091612644898557121d06560ca8ae90aae2b920cac49309221564482828d161505763fa87f30ea61d640ae81c70329100e06f83bf1faa3f2420189a1207d1e5e0f785ce8f0f0b341b6476182a21a9a3abc28b0eae0cdc52b8393129e28dc41d90570e26297a3abd0430e7e021c2e68ec10e2620ec1c9473f8e7e3b7c6398757050a2daa3abc73f0cce326c04382471dbe31cc5d08af3187e1cfc3338c9b010e091c5d08af3223a199481f82b1144d148671c85211c951cfe6b49095010e393c1f985cd20863dbc00880130e7e31fc1c9473fa12a197c800866507b209ec39f8b8b07251cfe4fc89950d3211f423b81d903a232840de81fb12fe047c6c487179bfa0bac67f47098b5610e458f470593f6369236cca3714ba296452b8503129d19ce04b8cb8833f067c45945d9819a259a2d0c8270edd133e06c84cf0d4d150603483d2829b3e5c014814c8687136c1a18d0b006236521ebc977109108565be8d95007237ca0dcc58f159504ee0dc81ad034204ec59483a7037204ec1eb83eb04290f5e332858a842b25941618b2f071e036209dc28d03f20f7c1f58973013226bc164828b07ae0b0c145828d07be07e404c89af145a2c7406c896505720ba40bd813b229a08544a643d7851a0fac4818ac3090e2bc441d871705862c044c182f71371049e04b81270cee2b221e9c3d30a460f5a048cab9012213ea25fc4bf090a222a29eca3f051a236a26fc0c1009d10b63848705147d106608c8555031e332a1d4c5c9075109ce06a8e07012e066c0d3853d005a217c13981d487eb213c23c86530caa045a19ec8cb023e22ea16ac41f109d09b63ab878704d90a660e1902103f502a605481fa84b3224424b885883530b840ee4169963a036207dc7610f8d036606c8d4481bb13440b440d99e2e18f44ad80d91d4e08fc73484ad1b8a03741fa8f0c81bb03743cd40d981b23c342ec877f01de202c6e287bf01ba3c047b8873e81bb3e641ef80dd067903662fe80d881df00c42e083fb138503662ec805712b61dfc405873b01b2311c6e240d98452091c0d48229048e10ec2ec82590efe202c2e0863d0e76137c131880512b6150402b820b0db201dc07480ef02660b3435380d900fa023c6558ec520061f1488940d99efa19cc1c2871f08320a6407d80d90f2d09661c285c10bb2082c16a85a081bb3c5c6a28409081622041238e69050a01a45d084ad1b8a03cc07880dd1e1a178c7628097196a096421681a291033c5c6a283d901d208fc75385c10c7a1b640d4c033059a1a9a0cec19d035205223d4c04315f90106020803f170d1ca64ac849d116106f656c81bc83cf0f6460c81e70e51044e0898c2e885f2c9c21741e78c52396c0f3408980a602243d44875807e452a439d04720da34d2035c23f00d513ce81d84f308a51466439887485bb0b7428c89348ffb20c417343df80920f7a049c0b7012e024c3fe47cf9eda1e2c89690b88f431b7c467410382063e9a3bec5c90ef91a9e3538e170b9a1f3c6bf86a71c2e44743538e171c461f3c6bf845908ba1e8446047cf99e6388c1fd80ed006218f425685c11bde1b643e746a787221a9c71147cf847e3802353c6a71c2e112431e823f1c0233cc1bd89928d4f385c22483ed0d4d1e86710843707b2386c22f84650f9e38641ff8e1f1102204439185c10c7a17b470085f511922ea44eb82870f420ae416d48c999e618f42e0809f0bda382c70085e3047e37ba440ccf30bfa18f42e086150d7a1b0c70a809f0592382c2f18dee8f9f18f42e0846b0ec21f1c2f58cf28ec317f43e78813082e156c30a46a79bde426470b469584222202301c5eb08d640bc3e345e38c0610ec6f144db807a00dc0218cdc8427298c4af40dd88b2012404c80690bce084c4d080c709821d8c07980dd050a206a175c0ed0b92088c414877300123dda171c6ef02f22fbc1a7825720d50906532895105ee28e20d1c7cb07ae178c61e419f890e12fa0acc13517fd04fe33282ef02b204fc2bd8359160a41dc352866d0172) (ReplayFast.packedGroup 6 0x2b520bec92b117a0bdc47d40e182fa242c1448acb05ee147c070417d8a3e05f456582f701c31a1c07081b882fb0a2c33640e19606245c0be890b1626262c5658b530a3e1ebc3d887e50fee03844978b0c82fb2c4c581898b02fa1fec3d98b5305122b2a0bec28d03ee1c1c288859100f6120c2ab80bf02fa2c32070c70703ee16442aa807b113612742438b1115f2411420e80e301c234745b8817d075e0304272802d09622c2217ac31f14750a764be81d321f238da0f5c43d0785076e2258d16837b126424b88c282ef05240ed817682b720bc41241399126162a09ac9a301b104964b284971115022e04582cd1b15022e1228dc902320af46dc808b026a37aa045c2c909fe0af46dc82451b9217440268dd120d223bc7b78ced07b2378421b8033029e016465887390e9a048443f8191075a37942fe846b01fa1ccc39c87c30f163df43a683b90116105c092829f07160a7209acd8b01fa054c27f823f19da36bc019805705a61f3c399874b0f3204d4092851505f904d66f582cd0312362a067c44919c502a60678a5b015229b42b8818105ea0a240678b6a815307ec09a8a7902b607ec0678a5b037a04fc53d813914da07ec0de813f14f604d453c82ef12b20bc450f81eb145e0cec0548a730a0a40720f5c34d004e315c11d86b90ec906f60678a5b0ac61e6a09ac13503f504e62b78a6c826b04d453d8139143e06f451f87150f4906f609a8a7b027e033c52d8959015229cc5a9879b0f5e15643f28a750d1e241a09cc0a914e625642868139147e2d4c0acc96b0f5d04e609a8a7b027e1c1c4ac81f7019e296c0548a73107e29d42ac8508826b25640678a5b18fa1fec3d98b53147e1b2c0f540cf92b202a453981f70a16033c337813514f629b44da850318b224743fa8a3f143e0bbc3f28647120e056451784a114ea167c0fd8b570aee1e8209aca6d026a033c4ac80a914e6140c51f871506aa38444ac80cf015229cc3438529026a142c53a84a30aae21bc7a54135815229cc067866f12b2142c0fb85550aea28c45368a750fea1f940ac40cf94f2033c3328a7a819f29e418081fb037a02a453989590a16167c0548a7312b2142c41b87f50fca1c0438c8a2f061e0d1c3238b85143e23a41b1813909420a0c0548a7312b2142c09a8a11019e31dc53a8a19153d0c065cb81bd860228fc4ac84d3066e06f43cd82ef027e0bc453d8a1f06760da451741bd8cca06f2269ca3f0e1e25640fb83750f621fdc2698a75125e29b2269ca3f015229cc4ac850b203a1554180870f026a134c0dec1bd14f5134e09f9067018a234c08c8a76860307ec17a856714d90bd651f80a914e62564285901d0efa1e6a0e4c69d164d02a60548958837b159453640a9839202a40fb830114f206f42b68b6b11a60efc4948a6d0b0e208c3fd87b30ae62d4c09f82f5147e29ec50f8b7f09a607bc4c7823f07222b6426f45738ada06f45b588d3077e29b405485870ae610122c3c5650aae29ec8338a748ae70e44054879b147e134c8618a7a89a70c0453c81f70ada06f446983bf14da208c3fa87e1177231642698a1e8adb161c0dec1bd051228fa2b1c56314d906f61808a7917722d4c3d788210ada17dc50f82f70f36155405481ff03921e5c1c98a53017e036c86381d9037915b62b680a8860302a418085730adb15b45274587949e1264474457386020daa2b6ca6320ca2de2180c523015229b418087110e3220e453d8a3f11a60e4c82b8a53017e40fc19b81d9074d0c0653680a90b0e0bbc3328a7b0aca1e6c0adcb97147d02a60fd80a914f6056c51f8301143e0bc42b6879a86030c0453c80a914f607ec0ad8a3f156e1eb44018a6d1e2615ca180c0a914f607ec0ad8a3f06e629b20adc15b14d907ae14488e882b707ec0548a7b0ada07ac4da8513023e1fd43f987530eb23eac51781fb023e02a453d81eb0c8e0d1c50f81330dce1bf40ad82ef14f226cc38c88e900de161c52740a98cca29e40fd851f14da159c08f88550fea1fc43f987fb0ea61f9c3ac87b316a628fc1aa86a1143e0c04323889f145e23a40b18cc120aa296c0548a750d5e15d47f646a185ea1b9a054c0a70a620c043238a13113e1f2c51788e9113a1aa40548f8f081a118c1ff852e8ae707ec53d8573147e1c0c6248a2f0d421b123cdc58f14da144c4ac477d947e2244624877d168a2f023bec1d712b20bdc1788a790562287a365c0e916d502a60548a5a8d2b0fcc202468f8942280207ac1b301aa03d2284c50921b2409c5c8467d8caa1be2336c49d162119161f684491d3917ce2f9900d22bd18c640985948c4732746f244a59cba1bba173c28b047e091417384a489df03f416987ce85cf23d44b982bd05ce224a252c2cd047e091425284ef05160a1c2098225044e1a5472d8973008e0b2415e8ab322622cfc30188ef0c121bbc0d8868e8c133a8c77d80ef1a75180e53780d8894b011c1438245094a37242e0823f1b4613bc31c88a5010e0f6421b91550bd912962fe85ff1b8232746d84413851a00a42099034808f270447a8047059219021d5c6a50cd9011e16483ab017209147d88047051a0b3401484ef044e0f7c22e897310323d5466c84a509fe268c8988990894b00a42c48227048a067c06c84a500d614bc18d8ab50cd517be28c858e87570a2c1648641008e0a3406180991446))) (q (q (ReplayFast.packedGroup 6 0x1d42d480ca87df2b6464743df8c7a3c4217cc63d0c8907562a2827a824b0a34092418781aa2bfc4358a5282a301a42f383d281ff245c07f815101a224343328b1d1b9a12b46a94151864e10f41b640ff81de39dc0de807b08ce03fc05f890d122d03fe0778e7700f6117c0de852f0cca03fc20e856f0aca303207fcbaf11e103ee144889881df03ec73a8d0907f203fc06881d51ad218f40a880ff01f6342422e84571b262f7c73880ef0b4639345ea8e6e82a303fc0a88b5f06d9054607f80fb1cea34240a880d50b9a194c46081871cee060c5ef83f9116e0a345dd88fc830f1734460811901f639d46848555030d07ae31e85a281ff07ac06885c107b203ec73a8d0917be18f407f8e6302ae31ec60840ff81a207ac6c98d0901de03fa0f5d13d03ab03ec0dece750b1a39da07fc2431c9903ee07f8d9307e6117473b8459086e012468480d111de18f42e08e711cde1e3407d85ea81ff06f407f836d03aa39c422b84191ced07560688d0901de393431e83fb014e2f7c0de84370b4639bc1ff865908d21f3207fc04b01fe23bc73740ff814e0344684863d0b822f7c07f41bd9c9e029c6848bdf01a239bc01885c11989061e5ae81c306da39dc2668151127d03fe01883e881a303fc37681871b5203fc73c85c901a2355c01a821f0ede204c75881871e4e27b47d483e51e4613dc07f8e790b9203446ab8035043e1dcc39d8eb100ae3cb461681890cda0db2068c0d107b21f6432c8469185a406479480ab030e079c07f8e790b92355c01a821f0ed63df40de913d08b23cbc2218f26837b03fc37640d19aae06f407f80d104861b9a068c0ff1cf217246ab8035043e1dbc40987730e761dac0de81871d9e3df46ab82431df6075479389ed011e22b47d480d1091211ac791807907fe055c79641d581560f7a0dec0ff1cf20bac6e8418781fe3c7c09884490e0104761ca83df13d903fe17382cd1aae08fc75880ff1ba203b41228efb06da2b3c39984ef057a3ba207fc1871aae02ac11f8eb100ae0f7c1228efb059a0db40a7803301fe0a4423d87c900ee047439940ff830e355c1228efb01560b341b6814f009a035407f822d04021b8c0ea850d08ba22ec0de816d1415075605c8da681ff061c6ab80ab047e3ac402b820b07be3c9c1228efb059a0db40a7803318d232ac03e878106de0e146ab82451df6053c01987330e721c7c3ce80ff01fa0be47948ee905a2195a0c3cf1f048a3bec098823f1aae11242e38eb100ae2d9c0a78786823b0b341b682bd047e3ba42778eb081570fbc055843707e602ac1ca83ee81570fbc08e80ab030e2292055c0ab1ba20fcc1f7418787b20fbc08e80ab1ba2355c074845908ba3c9c79782451df608fc33b8eb106da2b3c39987c30fa23c8c1ff858d1e59047673c80ab1ba203cc078818706da07542e483ef1aae02ac6e8804901d2035408e882900a2272c01641879cf217246ab80e9023a2e9c31f814f1d62090c77d411d87de03e602483d920d102ae05386ed048a3bec6ab803101d207ac1b686fd1d9e08fc75882850416015c5678c9d0e661cdc7938f7d0e8a0e142fe8411010a106c05580f90e3e11b42378165030e0474136805c8dfb07ac1b682451df6355c074823f1d622b3c39b87451fc507ae0f580a7048a3bec81f823f05763ac477482e505a6251a0f5c3ef014e091477d85d11aae053c0ab836d1e5a33441ff83d91e4601644e281eb1d9e0aec41943ef9aae3c7c1f784490dfa1c0684c8e788dfb3c7c1f785c7089203a411f86fc88d711a423586591e451bf65d98eb08ddb39e42e48dd1089e1bb476789cf1aad1bb66e88e790dda091c6ab82eb07b2201c61646ed9cf217246e8803b208e16e43178f268dcf39e412387b50c5e27b42fc8d57006a233435e837084e7011413946d5851a0df4249886484830df424382408d970f9c5e58a610fda4564362c7b10fee40e2354c3690a6d1a8619b86ef15a6231451040f980aa03e438f415f83a61dbc4099099081e057a34ec02910ee414c45f468f80922d62336c2c7048d01960d380648c9f32740af46418b321e0a12fd069069a004c12f426d86ca09b230bc3590c8118060e9821b12fa00ec6ec45d981da32122decdcb01b107ae6e88f271aae07ac791458792820bdc50341bd837a261a2bbc2db207515ce29481348ae3102427982468adf1bb447c456d96be0b3a2b3ce891cbe26c47284563946e415c52f442d8e1a10b452044d98b823e0446344b785122d8a1b8cab3096e027a0acc15906e111fe32c847b13990ee62a3823c80e72aac42084370ac6060c03990490d4d01ce0198151089e370c6df84d900b211fc24980730771158e227844d1b8d12068af83e9100a120430b4561850a2e82032c27300ca091a2adc5b30ca2195459f4559a26219ac32784f88a4f113c44245158386221a286c049018d142e0548485197e2c9452145099112207a00dc01b04ae1582282c0d500921802056c009015913c64f48528808301046f94117822e2c9a272c52909e210a42ec80d489bf44c42948ab318a9134e08f86a689630afc69844a38a4e0362250c6af11c10c4e189897a8897199c2de443d9fca07ea20bcd930e0a37421e1cdeb1b3a27ec6d541db87de076a1c5c71b10750da622c8476863f04cc5f4430f8ab61b52180cceb1a262f9c69641b985ee) (ReplayFast.packedGroup 6 0x1cc01780170b9a326c1618f7b00260e945599043077e156421881d7036212f42c1888e805f005c2e68f7b005e0e941ec80871346113c6f5863d04860f0a039cf7b00260e941ec8aab01b210c45e28072802f01942c280651ad23dbc00b80130b9a393c2be872d01ce1a4c34b85230f1e1c2432f81d5109e0e4a0eac43108820752073c0650b9a19ac328854708022acc8988f6f002e004c008808707e6393c82187210862430407382c318b630e2107c94f0b9a04c4032858514ae021c821820f1d820cdc1a98562841f04c403285851ede005c1f98e4f20860b0c073c1b104610196032813101ce0ac4107894e837b06f467f42b180ca04c407381fb14ae021c1f9904305860a64158811f129d0ac64bf81bd9c9636242568dfc82631a6c39f40e78b9a410c1f981c311463dbc00b8e4f22622acc1a989e90db101961f9904300ca070c16180e680cb0fcc158869b037a04c403242b19ede005c00983f30b9a393c8988ab30a8e223c219854f03ae08c2073c5cd20860fcc0e182b91146336c3688f6f002e004c0088e4f1ad208c434986970a461dec3c782b1010e138423c86990c56396c07341bd9ede005c00983f30b9a393c6b49043037a25fc66d88a30462148c3c78455056305cc6e9842e846317348988ab309e1083e2c2904303f635a41f98a57010e25fc1ec82b1023e1c5a032c065051a124c4574131841e021c098420f8ad61cfa098c5850e7e410c09881bd889e0ac2098c73f0b0a1a1c09881bd1c9e3b7a0dec73f18e6434a098c44f18690196248894280bf06f406884111b9d010e2098910807700ec68482450086352c0688065155a00ec1668d088087017c616828f01a234ec6a9868b0bea203439880431a6600ec684823f1a360b4c166815b05f9038607080a880bf034401d8d09009a34ec0218d3311de353459988051eda0c1c169805f0461019601d8d0905f20c1a021c03b057a342201dc04319c200ec098842d01a217141e985b9050e32746a740438262010c2168065087a03442e2804916a22ef43398413058e1174639818106da35542e69131041e3542032c0d10c7a02a410c843d01a204c4021863d048e308c3178d4f0bfa10ec5b0875719c2117402486731aaa32dc032830e887b0a34216c43d01a1010e6a5804301a22d0c67c87c082630344691842d1a9604c4021863d0bfe1124223442d81a2348c2ff863d13a611342278d55227a3382213c043084b1124280441187b221ca056c03501da02b469543d38b8a334c1118ce0863f18f43b789c70ed90c3e1b6803f04361db439184511a9601240688b331a9a23bc2c68d52860f08fc68d42819242165a070c31f01c223d4528894d050207ec1b98a4885030c7c14688dd0e0623d41b78899060e1ec43fb8e5b129a294446e8b1d12be31f41878cf115522932070c8f507a6038438988f5063e0dbc44c828d1f7a1ec43fb883b12120a0442a8c0c87a7185c47a80e1962603844c5431f851628d2182ce6b21323c12172c2e7048d0ac66c48dc7029e33aa00cc019030a091a110c63d1a91085e146850a83270a34521811f1119061681f89d9074e07ec14680a906060bbc00c80e905120c4449c82c714de0a3c31e861b2046172410b8d8b1c12113c0c981850042137450a807f0405085e4e48deb1b5e14bc1ec885084070d8c18f40fb8dde162a00cc0fb0ac20c0c07d8561207e27641d3828d051200641428203139a196454b82a1042e09642978acd11320362101c019207e03ec2b086d713b2179c14483a701aa080c1ff85cd069e088406f8bbb077e072421389a3209215fc2d7422181f615841448019050a080c1ff85cd00d2114c27981a3084a2272101d03f13b20e9c146840b082214a415083bf0152290c514888c803303ec2f3828d01aa006432c8c7f032e212420f8b78803340fc4ec83a701f6179c14485610562199437780d1050a0c1434382d100d203a41ec8019081603bc15f8f5302b608843b987710e761e7403c82fd1a7500661ec903f13b20e9c06a83ff07a6006455e858512fe2e0a07dc9d908c20a2410180fb207e0e9c06a840909de14a41728cad17922e2c3298cce85cb0a3425f80a903f60b94521888d085a04cc34844efa07e27641d382430406102427f8461051a03544d983e309de13de14680a905ca290c1788cbe89df07ec4468a99197d080e2308243051a0354101821307c731fc66a4203a07e27641d380e909de3f6c13f8203024a0f8a277c28d0425118612180fb207e0a3406a86d71716084c1ec824301f640fc4ec83a701d21014204841105420b8415f8f5308c21a1c4d986650dde03444b480ef06da2fcc3eb8d4c88c340fc20880d50dae2e2c5c784258546276406a8401057e2f4c06683810d5e1a9428a8551127a10941cf802c87c725a41f1846081f7090c2e683a10cce14dc07d8936874310141d0839d1edd11be492894e88db0a34235c4910151110e14680a8887b18f405442e5890a286a15acc7f032d06560ca8892851f18f4068419585de40fc146828f047e0b9455c819511320aec15a90e10a5a329c12c8acc851f0bbc81f8211051a08fc113875b0a160a5c316828f19a9006684b828d08c6119c2ef841f18d6006220dc5c30fde2f6c3dc44198c1236ea208c7cb0ef614a2006c1ff017e41944ec800c8197107c5dd4075808a)) (q (ReplayFast.packedGroup 6 0x2a2055c48d003501ee31e83948037006414482ef051a006c47e8ac103ea1c3485087b10fee121460a828d00f6120c03589e501560d7c812863681570a3403d8665090501ee14688fd136a18da03ac245030901ae05f857b19862d7c53b404d809a006200dc0190036013612282c30309006e00c801b0586035200dc01905120bbc654804d017e02ec05a807b157e13fc1c7801b0a0d0136385801905120a340358ad113b6091403a855d009a2b1203ac07500320a244ba89db1272029c177859102ba047c5614075851212a2035c01905de07ec2878a99149101366358289051a15547f78259124e03fa00dc4c10cf20f2c27d401988da4254035801b00320a244494019851201ac026801b00ea1bc406d80ab19aa065c22c8019113213b41f540198156032c0e6804d01b601d43788cd501be02f414282890032282c0f7810d052d036e4ec80ab019701d437886e9009a0a14144801920ca032c0cb8c9d0cd20cd2055c075003601ac14480ab0d0a0a1400c82c90a5215c2055c28d161d01d6026875d051201ac00c801b0d4a0ba415182a100ea07fc49380ab1276085a055c04d0d4a1d7417482a30ea20064150828900ea07fc1ad892707e2119c15b82c9051a0e8c5e780cb042501d602686a50eba0ba4151875100320adc144806b0592006c1588fdb11320f3c140406b80d60a2400c82c90036425414280db09ed01ae026801906161d7415c877a809b253c0268a5700320a2419b86650ac5013600d828910c9006600c802700360134144846e809b006c00c813f05120354013804d194e02ec05a85890dd2315c513404d83fe04b4095865d016a01d2013c187025a2bfa00cc289009a0494013866500d6328c00c81690326044200cc04d024a01ac65186a50cca033414480d5003624f44a788830076053c00c836d186e0fba035c04d019a009c09280d508ea19fc83b866900d605fc57a819680d701340928475051204440c98295168a0a84073825700d62762013c125009a0a2400d828d0cca226405582591946009c1508c070d0608e411f856d07a902ae00d8289009a199444c803b07f602aa092c04d0512006c0948665024905fe06f81c882530134144801b051a199406684bf0032065c65689a1148d036e1238ba107c5013609480db009a006c144828d051e222a00cc1950031036e06d80df009a00ec14480d500360a1409480d107f622640f78169129e053c1b681a302fe065415d8cb507de026411f87fc8347089c0bfcc8f003105a606a80cb073a3ff41d040cb8eba1b5c065875a82531a1c02680db08d200ec06883fb0c7a03a424f85f481b7013406d81118076006c06883fb022204a411d823f003205a405e80b710b505a639f8c150d2a150420541298cf61a1c01d80d107f603545588f8d048e106c39f894f05762a6a088c2850512035449e88990eba04440138ab115720a5c123831b18de06541138831016e0e640bf875a82230a1406a823f003202f405b8589131e13cc18d40db80360a2427b404d8512006c377804d01b613dc073c8a9004d036e14486ef0036036c07386a10de2065c44982850542327419740e785122b4c53e851f05ee0a3415586ef12721bac35d81970eee10342c887f10fce28f206dc01b009a0a2437780d501b61ae41eb8ff881b7199c14486ef01ce006c02680db032e0e6c56980d516b60a14088832f05422e84094841f124904a61a78247079a14e2073c5b305520a1459f40db81aa1bac239862d0c6a199c59f82a91775013614486ef01aa013466a827f0de21bac35a86a10cce2e2a026c39305121bbc02682a109ed013614486ef1bba160402680b700d70a140788327202a0b3c0eb817500d501364ec846516b60cb200dc1a30512036c16485d1009a039c0438187114a0ffc094903f13b208fc20c8f9100361bbc15e83310dd21bac35c85e90e5d006e16481870422199406681d5195a1a044ce81930e5e0cc4153801b0a7104a60d180db01ce22941ff804d0592021c0c3828901d202dc22e84591f2e0af416686a702d2199483b866109ca075427e87e9032600ec7ac8ef502523bca0c9c28d067105a60d180e701b6229402682c9010e061c1ff845908ba0f64144809f0bba1bbc11f8a9f21ba2dba073c1a301b6229406c80db042205a40c989a30812039c0d8c3c70981039e06c80e7032705a406d81a3059a1a9c02685d10592084439f865f030e11645dd819282d3036c1648289207e27641d3823f083205a43328ff9094905a606d82c913b240fc1d380d901cf0a344d184030371036e0d180db01ce05a439f8289051a088427f81b10aaa115c15a858f15810ad681582b4836340ac0d8828d08ca084c06f8d67083e2122110c50f01b1039e0d189ef01b70a140d180e7009203cc07882210e7e036c52982d2837306e45dc42d38cee1a9c1698c8103250b4e123840910b62e820b4c2210a5e05a4110c1a30c06039c07880f307e602fc3028c8103261a9a073c3d901cd068e1468a03044202a457090991495043684a85e7017a02dc016881b04ce04342d681a30cd20722110c28d0152088411f863d1e0a16d47554193832607ea158c0db179e00b2118c28d154d075618d852c837312144ea8513135906c64aa84a281cf0a340548ae10c7a37241758d4880e72ce40dc8998805f10dc2e68ab3002e) (ReplayFast.packedGroup 6 0x4c441d87130b0a25fc063871b190e20e44d18de9089e1b62098c83b0e36321c314811d0026008c14083bf134614a416386d501b10476314801d0669031e3148c37008a031a069c0d30c52007441d871b05821b84643828705ce091c0858ff108122e843388023052e1b5409a410b81a620ec3708c870c52317c1ff82810216347a069c83b190e18a400e804b008a004c38d8713066a3de42c28b4f1319033e0d2814918861602020c44f019d00a682183f31c9e35a40f3808700521d9c0698da11bc233b40b58d8b00b2010452b81fb023e3322069d04307e6393c04380291ea6005c0f380d30a923392069c7670d7a034c6cb863d16661204318880881a718f435e8cd320da1362014c01b010e079c6b483f3208600a402081fb0c360bac8114029889e005c31e80d301da104c01440d38c7a113c00d80170d7a021c6b483f3208600ec020859503f6205c0c6877501a633ba00dc017010e079c6b483f320861b4c00d811d008207ec43982eb1af6063c680411d810e0fcc3b380170da6410c7a981e71c9e0474226816b00f6377c2408cea823b021c1f987670036005c36986bd1c9e410c0bd811d1bda04c4675417b9ea636144168d8a823b295c04383f30ece006c00b86bd098e04746f38ce702630c7c669411d94ae3dbc00a8017229a13a4161835912ce1d5c1a7833c8037005c3698f6f002a0fcc821801b1b3e35f46d0844d0c7a04c452b84c71b364534161817b06aa1d5c4458d908037005c36983f32086006c0768cef0c66047200dc44f002e1b3c3698f6f0026079c727801b1d2a3a1c31e85a300522c5c745401b889e295c00b86cf0d921b4c7b7801303ce393c1f9904300362c5c014863d1a1a047200dc44f003607ec0c78d0d1bee07ac6fa401ba0a6155c00d411d86b207ea020c01707fe410c2e78291107a0e4a00fc7a9003e010208bc48b079d006600c8116801b003408e4273801a09ca120c00d04810f4e00686ca879f0034678405b801a016a1e6c00d10e10f2e0068bca878b003434e43a7801a1fb219ec00d06790d5e0068356874b00342864063801a018a0bec00d02f909960068264833f00340cf4177803205da1d1c0190a350e86006884a81230064048439b80320fd216ac01905a90e6600c8c7e871f0034339437d801a1ca21bcc00d07cd079e00681e685bb003416e436b801a25c2030c00d00c10b8e00c82e281670034059435f801a229a1a7c0191171026e006809a867300341b541c98032072219ac01915b10cbe00c88aa865b00342f2430f801a30fa185c00d11ed0c1e0068cb885fb006462a42e9801a0de2169c00d10a50aee00c8434846b003411a42b7801a153215ac00d11410ac60068b548557003459e42a9801a298214bc01914150a5600c875a852300345b5428d80322e7a144c00d16c50a160068c04850300644cb42598032307a0d7c00d035d095e00c8834849700345114231803220aa110c0191749085e006837c842300342a5420d80322692102c00d116507fe00687f883f3006442741f5801a22fa0f4c00d10f1075600c8990837300641fe41b580320f120d8c0190dc9068e00c887a832f00346554195801a31a20c9c00d03d1061e006875e830b0034422417f803221220bac00d03f105ce006824a82d30034106415d801a234a0a2c019183904fe00c86b2827300340da412d80321d8a094c00d22c904960068aec822300642c4410d8032110207fc00d173103ce00690a681e300642d840e9801a187a073c0190851031e00680c68187003406140c9801a032206dc00d052103560068204805b006401640cd801a238a065c00d11d902fe00688b0817b003446d40bb801a23aa05bc00d11ad02d600688d8815700641a74075801a2352035c00d1215014600688e6809b00344724029801a2452013c00d11bd006e0068912803300a4006c019001a02ac2214019817601d400c800d086e02d200cc0bb01aa01d40068437009a0fcc34a80cb036214a2006c019004e003434d8027009a006c05f80cb009a00645af82c3194d006e0138cae801b01340ff852f001a31b483080ca801b2c74297801b009a3594006806b0a8d009e028804d00320b0c013405180320c4402840b580320fcc34d80ca80a30a244798a57129e01340ff801905de0a3405a8b31176e01442818fbd04621ebc2c788210aaa155c2fb8b2d154a05cc0a18399038102d602681ff1fb60fcc7fe869480a30064177828d176e3ef43d78821166223cc2fb8303090a2a8a026c0510032013414683f3016a032c34d8529028a201a028c0190586036c1448051009a03c40798019048602f405a869b01aa02dc1468529100e218428e83bf07321d440ba8193085902f600c869b01aa013405b80bd08ba173483488ef09be14a4502851d0cc241dc0bb84fc80a30064188801901961734026845d048603c407980d5016e02f48348051140a147409e855902ee41dc4c84051809a006406580bd1342117412180e720d20f64159828501e203cc06a8245134603fc0668661032e129c0868193128a1b740288019048a044414680e91e0e22346b88cfc82230a3464b80a8821b03a401d89fd1ce903fe06585cd0cd6156c377813881cf0c0c00c40df9882215a06dc3270099032e20583eb003502ee161801880eb01d400c40b58a6e101400dc28d0036)))) (q (q (q (ReplayFast.packedGroup 6 0x3b403a85c9208e2d8401089cf178e1dac2cc85fb010201fc7728e9f03163db413684dd026642e2045c0870432027421b80a2810f011c043808b1b41021e04382e71a29021e17380711d2a18e407680af05860342038c04705de027421b863908ba115c17382430516021c6d08e8d1ca2345402b820b010a0e1407680311856360c05e87410e861d242c98f6d0e3e1cd440b90b917ca01c42ca8137019a0fe4381811b0189021e023809d08ae11740438ced10d235ba043c5c9008e0274173828708ae117421b863901461f7c43480ed139e17e401086b71dc1011e0948087008e198c16180d102e6205c3ba81d3102a1efc04e84370fb634520b9c09d086e18e47d38fa90c321bdc2fc817308b62a747704173953a3b9206ec6c301b904a604380471d0629540238663013a10dc31c8fa71f523b5c06b8f36824f1c9c71b4087813a021c2314103813a10dc31c8be71a5d021e04e8437048609141438663193a028c081812707b2426420584051a2a021c7284127848a0a1c64e809d086e028c081863901c21f8c089c639013a10dc0af4103813a10dc31c8ed717ce3a0a051c287014502760e3809c814718e46768da10fbe17fc2fe86231b69027631c80e1013a028c4a781030a2e295a081cd7900de009a051c09d0c72038400683ea813b18e40f380e0810f0ffc0ed8e82807b0bbc15b83d28073277c05c821301ea102200ec09d00c5004e01e8d3d022600e46a3801d0146352431e80871a0e049c35381030026012413a8cdf031e21cc1d480a903f60f64343903504bd049e00e80a3010e341c01e8d3d1a92049c66f887307b22d7a081c01d0146021c683803d1a7a352431e811302061af40948b6119be05cc1c783710b760eda0c1c5c10b42087a094c087014617f41628d408207021c6838d490c7a044c53540a3810e341c69085ff0226352431e89d2810f0b2400ec03d1a7a021c6a085fd0072351c01d86c3022635242e0863d0c2a204439180a30092007435388751a0e040c6908195057a32dc59982711a7e346447785bd0bd9040e01c8d470076021c6a0801d0d4e21d46838d490b821b0c0898317057a34c200ec03d1a7a044c01c80870146352431e85c11a82351c01d86c316be00746908317096100765de82730152007420983a6814711948218298810f00ec01c8d47022600f469e80870d4e028c22c8cdf1a92170431e86f7102e1dd411182cd1a0d028e01e90431a79021e01c8119007a34f46d482988073044c01e8d3d227a173466f8d490b8218f40d286a7007204a401d8087031a040c6138d211a82028c306845708661cfc0fd85791d8104a60d286a7007a34f408986d30252350422b8183041e295c6a184c301b104a601e8d3d227a337c1648128834b0694165803a834b00f469e85cd00960eb46a08d49227a337c043812990d2341a089c03d1a7a10ec4208da91a8100f6224803d07220b3408981eb1a0d00f61c88281047e341c3538d3d0252337c01e824e825334f42248113850234f40948281047e044c6834129847e443c68341139a7a352414081131a8e0a5c16086a7086e10fc26481291a82322c6a1411389a2132c26286a701b2350c1938653034a069c0f98112858334f45019098852f04e44f0809712da109a140cd191a9234f412382cd06f60be201ec11919be34f401e85c7082a132426884cf1a86351c3298a03072e1edc3e18f7d052e135c2738d3f1f720a0468c4297896a33342988c931a8107ae66f81eb1a790a0669e8cdf047e341c0f5ca030d19021e2e085d1089e18f404384571a820214325881510221d1c3918bed0d4e08fc6688d1907b217b2089c11307a20cd20e3c065072506f614584b6835714247fd41318b4a04c20d2c1cf038d022601a808882f7113c3c8416b866e0b8a09fc13f084505660938960826b019435140918d0a0242098c5b305a904760d2846482172a0c24c853c821312741554107866a06ea082c0ef1cd903ee1798158818f194435c80aa81430284205828b063a019427f83a707960aa41bc895d06e607ea050c06507b20284205840510c213fc58c80a10516396c14380c703b2018c030809d0aa603ea063c2e70cc60a1c0508e5b018d03ee4d4846310c615f418585431a8d031e0c080c714d232141c982a90c1603b45e38467035626ea063c1af119e17bc1bc406580ca102c17380c700ca3fc41c589730c52321c00e8409048e0f041438aeb1346036410b84930eae0e7c29f80230755031e0328ff1190e268c032840b190e091406383d9048618a431c830301a630dc1d28da9060e11747bf82c31031034e7a983c301a603b41ab40d39a2221cc6bc406581a601944b98c870c520ffc7a281831a3d034e6438c5e80cb321c0328c5f018e0ffc41e8f451b52336a032ce5b0c5240d4643806521ba14a42db897e80cb18a481a80d3086e03240328b4e81a70b9c314863907b2034c6bd8d1310e633ac61b80c9060e2efc6af8f3b02bd034e3148c8701a630dc1838c5e81a7321c27f8629206a396c1c580d303f60b9c06381bd023e053c19f858a81a7253c569895d12961de42c3901c818f20ec64380c701a61c6c38986df0dc218a400e810b009614fc0118105020e042419881311126047407d413185da19c2085c10b0815031e41d86e1190e18a409880c71a3e335c0258c98818f) (ReplayFast.packedGroup 6 0xaa018d13d1b52003c2eb82e7006220143e185eb0a323a2a018c00f0c7217042f8401785ce000c173802107b2003c31c80310b8a005c015c7d522bd005e023803105ce0084019840508260a1c31c8017193a376c21d802a802f18e46d985ff0fbe10dc00b404780620b9c01083d905d500c61738021006600f41ec8287001e18e4023803100da17040388e59193a05ec7424071889e35cc7f1406d850e0b9c01083d9007a00cc02380ed0062003c31c85c107d1011e00786390ece36446cb838322be175c02c85f3100a35f43e185eb077a366426b8c9d1b1a07943218e8f1b36193415f8d8e80670b9c01083ff006500f647a82e708260084032803c807f299c181848706ad00ce010840b006623d4294403380660084205852300ca104c01e40338042102c2918065082609040504007804201941bc4003804201941bc84130042000c47a8007066e01941d381fd07962b5c1ba86c50551001e1c88065074e0e4c1bc81fd07962b5c1ce82a90a2215942c784d505de0464760400380660084202806507b20a1c007803f0006327404d8d0f0bfa109426d87a9032619b2001c4490cc6008403283d908260a1c00786391a0a17fc023800700760e9c1bc8619088e0cec407800304a9011e1a18424800f11242028007064e0d6c00f82f91a06090c4c08bf6800f10141ec81a1036606b400f800702d21e0c43085d2807f112484c40338042019431c8d0b006634941c98287193a356c685800f00420f644398ce3012e1014205806d0de900ce2ff8393086e274a010c287001e18e407083ed07f600cc010804119c61f8c39e8b611ab617fc3274021806600843148c73001e18e407083fb07ee104c72d8287022e10dc01f8071008e33a4688873d1ad501c621b863908ae327420e90dd0601011e23285810b6e149201fc0330042003c31c80e107f60fdc2098e5b050e00fc0238c9d0bb633642d28cd10375011e55486070a32011c22b8cd901c6041a023c1351aed00fe0108e5b155218a4639800f0c7203841fb8413066e00fc24c83cd021500fe24c821680670084314863901c230dc019803f008e116422e8049060e336412b81d102da25cc143811117420b0c1724047804200fc21b863901c218a461b800f07f60fb414387e3008e327422f8d5b00db04e400f8182808f3ed4692403f8c72045c0704033986e14dc35483a4804318e413280e0801f003c172809d00660a1c032806d0c4e18940388577207600842738c33073a102a010c0710066003c03282e520760c7401f809d050e2e842bb82df00da189417380211a2a0a2c72d897307b218e422983ff1d06011c72f80d70f6a118a023c0371cd617fc49684711b421af4023407180da027401982e70042003c735828b00ca10141ce899f11ea067c18d835d095e284a036c00f05ca008404e803305ce39ac145806518e6067c11d823900da101418d839f073a0d743e58a130286045432d8231005a04fc06a85ca80db0084007803305ce39ac145806518e6067c81a8d1505ca396c4b982870aee0b7c01f80471b4203b410b404780c206bc06a86a1019e034201fc03300ca003c172903b013a0a1c2bb802105ce39ac145819f047600fc2058e9308a60e7c1ce89bd1866024421581b4807f008404e803305ce3a540078e6b051601940cf82e5050e15dc16f82291a2a10dc31c83ff0dea2c64741846701ae026400e8e91006e397c19684c50bfe37fc02e81e900e605f406e812e8067008431c80e1006618a463982e71a2a0fe42978e928067003c17286590c72038401082e7064100860458020805717f44e94021813a10dc31c803301a20084015803f1bca2d8403682870bf23b8412d825d02f20afc72d8330807f035c01980d1013a10dc31c89d314d617fc361808708ae3b92015c03301a2172410e876f102605ca010c03301a2172404e84370c72011c71f821d007e274c3b9876f005617e43a388131dc205cc068809d086e37940108bec806701c4019408781ae044c76b40718596011e06b85c9013a10dc31c804708ae11647da809d086e3b947078db5031e2f1c0768d2e808f086406b85c9013a10dc31c804708b6085410f876f10263e9c0af8ed6808f027421b86390b92011c20788170eea074c09340479dca383c4cd8ed68067172404e84370c7200cc71f803f0e4e274c015876b0b3a17e4770878b050e0c8c12d85a71dd900ce0198f49013a10dc31c81b71cb60a2c0238de516c217e42ff8ee10ffe3cea023c413008a06140ac4033813a155422f80331c7e0a2c2aa809d0096396c232841301fe0562019c5c9013a10dc31c803f0e4e274c01587730bf23b843a3809d086e2a746f2818f0162008603e8f3a801f027421b8639008e01c40108459050e09140078e8d1e9235bc01980d1010e302c77040338d8629aa007c047013a0084145824300e20914143808b1a2a0b1c1228e9508b2104c6ff8033001e0344361808f03b2028a047c2451d2a03443618e5b08b201241e28413011e0744051ccd9074d023e20981bf21b9003e1228e5100ae082c1c28e5b0092104c21b80ff010e397c157808f017206b40518007005a03dc00787d316562fd4234853302d2043c74840a38c92159a045c5fd013a10dc31c89d2810f01241b5402180e20274232808b010e01c404e84370c720a1c64e82430206)) (q (ReplayFast.packedGroup 6 0x1c40368129024e199429487150136059c1a78284825300ec1b680d11536047c3094127821201c2092c36f0d0e06f417d84d28237046c0098d5d02a633da08ec48f1e65022e0458ce281b7087c06d877282373f743ca411780e212740ff41138722044a08ac5130379044e29b909881c70d6405982ce80c7038c6ec402b8812268c1df8063005504461418074821f1274038410d8aea1282085c39f08ae0aea083c0bf03562214293884d0a7504160ab8760820743040c340ff80e228d43f58389129903de02d889281cf319c16740e39fc23b5a070c071093a085a04cc09901bb0ffc039801c813302641ec824700b619941ab8893002629a42ec4099819210dc193801f00e21af41ec82470cc6016c00e82710cca224c305809915c21fbc10f831f1e09036e3df87da802f005c1d940d7953e327425c40d3877e24a40988141079210141ce839f01560bf4259802c819f197c22540c589220382060c2930a5d02f600e834703c102a606080b9005901ae512859f00d50296050894e80c318f40384003864e01141668201058e0d4c5da822d02561b8c141800304ae01841234003833601140a480a501ce03d4294847d0005029605c803c8147028c294409f813e0a0c0b883490dbe0ccc4988293014a2aca04fc327061a027c0ca82bd1e71027e18680a90e320dfc0e78665050607d432381bd048e027c0ee8ba11ff22a7c023855b019210dc12590dd0b0212ec0fd806d0d82047c1ec89791bf902c603880af893a0d5a054c30d01521b7c1bf81cd0506091c05286470a8e0ca2054c30d050607d405781950152091c37081a91ec102be0fa80a51e720ccc15e81cd048e0dfc37088c5077102a60fa81951262091c2d588c5047902961a586b11fda02940598350814b0d2c0fa8283061a404c0e69015201631440ca89310702091c2d5869e814710741df8d2908ee12bc55d810c8143124c05f409d86c619d4400409b8d5a19a416786db0d5502663e087bb0eea204c5c987dd1d9101ce8608024808f01741f983ff008e01cc0124097861a0072039c45908ba0124494814d08f20c1c0e8816c808f025c1ff83f3073a1164024802506d224a486081f90f4601cc023824d1965025e04b83f307fe24a40124097832e0b341f9845908ba025c40c89dd0049025e0cb823f06a60d340118024801f1984007402187320082049c27d09561e7a048c263003901ae035849d01c101d6038849d00e900de22480370c820f6a047c63d01c1006636386cd0cca00f421b845708b619a404780190122107c1a783a303720e1c29290e10a6e038464b90991baa3cc459b8f3e8123023c0c34019811e061c16682bd0cc219a401e86c70d9a107c1a783a303720e1c66682250031023e36686c7007a115c04783870809023e1d184390cca1014499840a811721cc6b040398c7a3452001c0030071021e001846a80e7000c1d04071800602a2036c00306f90196001809280c7000c16e405f80060d7a02ec0030671016e001830e808f000c174404380060b4a01fc003046900f600182908067000c144403180062de2015c00317c10096001815c8047000c09240218006178200ec00301b5005e001871c801f03c430780aa800f284c18d40038516000c01882ef056e0b9c0038021082601941d3870306ee210c15487b10fee3002001c2e7004201941c9801712e6007427c81cf05ce008420483c70062102c2098e5b050e0e7c0ea8023193a025c232828d0b020b0c018824305ce005c010840b000601941ec84131cb6003c31c88f504d200fc07780350822105a011c017003a25cc173802108160e7c0ea839d09f2075c01882431202000c1ec84131cb6003c011816b055e03bc01a8411005636a422e802521ba060c792402b806a18e4382402383be073c0eb80b9014a0eb40e0401d85ce008400b8409078e00c412189010816019472d828709ea00cc01e839d073e00ac118812d0046007422b86531311007672d82e70042005c205803104862404019803d050e019420484f500560e7411883c7073e04b4011805b09c61194023801d0085016e1cf839d1b5202e409e8988808f0b9c0108017081600cc20484f5007a00ac1ce8031048624041e3839f025a0a1c72d80650462008c10684130a32017c47a803e808700c412182e7002e00841ec8639092a067447a8a6f01a5008e64e809b0046125408e40239db20cc40118c4b04b500f617381c7004100ce173802100ca0e4c06a82e70042005c20484f5078e00c4121890108160194143839d073e00cc031813d02ed00ce06a80230b96194c09f84ba8057196c015403185ce25cc00b8a2d0042102c2098409050e01941238bf108a500ae44e8aaf0289005e00b803d05ce008403283d90826396c4b98287001e18e400182e5045201840158663080a2fdc618857718ea21840508007056e0a8415180430062334c3b9876d0e761c8c2fa85f10d120bdc2ea807915ba03ac57187b10f561fdc3c2826f00ba40e44b1403182a22c6401883270d4204141b681e31ce500c603082110062026405c8e7b00b500c6641832d018237e415a402b802e0b9c010803d000600ac2098e5b07fe36a4024913d078a027c01885191d0d00c600785191e86178c76d402b802e0b9c01083d90826396c0078639075e000c2028da9009244f41e280310b8a) (ReplayFast.packedGroup 6 0x10dc1f98019013e10dc00285270149006600c84490032172401a80da8033021c00c401b84320014008801b059d006600c80210b92001410c8011006a086c3b687230ee61cec3a7876b1efa0bac04c83051dd638dc6ec814f023a2dcc5d383b502420024038848903021844064824b1e6e116c5d1813a80430f6400c80050432004401a824704361db439187730e9e0b3c501832b18e20e3429b814f09ce02644e6847f076a04ec1318c2302ea018a00cc06f0432001400882cf00320d4c0fd81bd0042047c036401980de011c2e480190042008c10c800500221a1c27f8035059e0cdc0a78b73174e0bfc005903312a5008e01a821b0eda1c8c00282eb01323722010c047003d006603780dd0031007e01a821b0eda1c8c04c80208033001410c801109fe091c167833700b6285c51a80fb14a10016163802308920864002801f04361dcc3df801900460c4488789f707b20e3429b83eb099214ac2738b431ae9008e00c800500c2358200cc0190432001400f821b0ee61efc2e483b08033001400c824300c23acc02b800500223bac07e82431d66086400f821b0ed61e2c2e4830d003a01c41318bd70b360a7c18a80230509006600282191c6e007c10d876d0e46090c6128e04800b0b0c002913d00320b1c01d80471b5200ac6bc8d7b0b9200ba015c5c5008e14d43b78813005600bc3258d6c805f14d43b7881300221b0c7c38cfb005e34da015ccfd1aee21d46b54019858e0b0c002913d003203441218da90b9a00d410d87730ede1cec409802b00ca3ae4725805701f20622032c5c900221b0c7c38e3f1dda00be0c880a88057011c7248f4f10ea3d447a340298d86037a00cc09f0d1e0016163800500c20b0c01d8ced002234e46298d2f204611146b7802f2046332a002c02b072a0b1c121802b0586034400c8005005200d410d876f0b92020c3b98747002202b40688ee31c922fb40428f47005f115c3794029806a086c3b9873b1bd636bc02b809b058e362a002c019006a0b0c015821b0ee61d3c0688029089e0b1c161802b01a200d410d87730e9e006401482430b9200d410d87730e8e02b400240299bd637b416381231b150066161802b01a2090c18882ef00ca0b1c01489ed003200ba014c5c9006a086c03d87730e8e00a42dc87bd08ae2e2203dc5c9006a086c3b788130ee61d3c3b580111b7236bc5e18d8b01fa00a43e7845705b20b5c6f283851f5226ac0448adb0dfe18ec35f808d028e3dcc0f8812080cb00ac1ca82c7058600ac121807b09fe001618681c3127200d410d87730e8e1dac06882ef01da01947d687bd000a02fc040807f182636b40c682030f9d01ee2e4803504361dbc40987710f4e1dac7b680d1002237b46dc8daf0dee1b0c7c3805710ae23346f28db50b3208bc131906f062a0d1413083e50322379c6f083671b1500ae055809f086e00d41218d69089e0f64188821900f600ac1e140ab813e10dc01440a9899a16fa04fccd30eda1c8c04c409b87f2062204cc63d0efe16644e94065802212b40768e13103a3bba027c40b139900861758d8a8023005410c804f057200440108065003a091c6118237057e36a402380e30caa173405586fb15650196186809f000608b410086e118c6141432a81d90d4a1be2010c2b3002203240278049018600841418065030a03a412582b90432091c119832701ce17340638332804300440278049049636a415c8219003a0c3404f800301ce0a942e6825900490046008801586220c0c05840118572013c10c8247057e19542e68011038602cc7608bb5003a016c02f8c23046e02ac0108ff91696039c00a8b8d0c1d00862e682191d8206ec34b869308723dfc01240118432091c15f8f5304361dac76982b9004200441318283184609dc11b82330152195402785cd015617e433280d514e219f418a8a9f04a216040d58ad31d99004615f8021009e0ae400e8099016208641238ba10e323b7c7fc837f11a207740e885af00222e34204809a81330afc02785cd0432091c17082df04762bcc14a840114de1c540788fed00da10e40ad88850ad2272471e4021809e08641238021050609dc11b82790466173405780c704f6100404c890c815f035433e40218432013c12382bf1ea6086c3b8879d0572007403680af174202c410c824703f60afc33281bd14e2047c010812706d902be0fd85cd0caa0afc16882df052a049455986ad0a5e14a47f683ff14262e04197810d072502a607b860281373dfc0c3404f85660afc027406f892e01c2027c219009e308c15c8247046601bc32b8219048e08cc1418071022e0f7a037c04f050601bc10c824710ba08cc17a80611e09025e50b80ff02662532037c04f0432091c119828305ea254c009806f0199013e04b82bf01360ae410c8247003a0a4c038803d015e0ae4151823901520864027822a823b38dc08e8d60818b101c02e409b857e086404d8247174204a41f08407129a031484c811a8253086400e80710136091c5d081290cca02ba094c2b903f601c410c824700da04a40938a710042127415840218d0e1a4c34b81bd0042047c2c0852119fd008615382070042071204dc2a305420ae410c801f048e08ec170829d0ee61dbc3df8813003a198c04d812d024e1af438a83a3087217e4036811b0c3a2d0c4f6412d82b601b204dc21903f6))) (q (q (ReplayFast.packedGroup 5 0xcc860839b003a115c1a9835500da07ec5388fd28017316c0584009805202e43ff4001800210dc0058009081600c2000c00b0012001410c801704c6308c141801f0816003484c8009006a086c3b58ed30002004452282cb004600a403e80950172094c2758eca805303d40794023a132023c031401f801600242038102802f0864002824700160024008804f00160024062400d801600241f5400b800213fc004803504361dac7698119000a08641238017001601141938003033604ac0d3805b007e0074021802d029209cc131807d00ce094c1ee8405012d002e004800b00c23b52005c0050432002401a821b0eda1c8c00f9099001a098c611800a801b00440028219002e091c00e800d05b62e841848528801b00d410d801f00e201d400b80090eda1c8c0118249013200341474023a13200d410d876f0b92027c0688dd901063b5a00fc01704320014004803504361dcc3df85c90002007c1318c2307f61f6c031401f87b200440028219048e00744e680c1121a1ffc2978755024e024c79c400b8132018a004c0010016007c0308017208610dc068804b0012000c22c801d08f60092004c219000a091c038803504361dcc39d876b1efa172417580231bd6055c6ac8079001212243088de5171a18bc6f680291b69005e1658000801f001410c8247003a017c11b8c23001e005a00fc00b00020fec002804b07b22d1c10c824700220fe46b285bd139a11fc11982831b5200bc102400b80de002c0238219000a000400882cb0ada03441ff9043086e01c410c8005006a086c3b5878b0f863b4c00882eb1b72378402c8f0709120eec2cc859b0f2636d40068019984601d2006c365000a08641238229006a086c3b887a70ee61cec3b5878b0022082417580231b7237841c1805919623c1c0aa814b01d609ac3c481cb02020c64395829b02c20bc41a0400b800227c404f40018032003400f80050056086400882cf0002001401583eb08162532000c0a1000a08642e680bf0b9200d4123821b0ee61cec3a783370022253c02b807700a601540058001030207b403280a7009244f422c832501d206142f3820d036225244ab836102c6157c0cc40658b9200d410d87730e7601dc00581ed0e9e000402a805300121dc43ce876b1efa008c0768f891bd613346f6819908ae05945fa8de480af126c038402f87f2375a015c105029e0362010c6fb02fd007e00c802107d6102c047400d8b9200d410d87730f7e0ec40158e37001a001435385c9003200d410d87730e761dac7be8e4907f2007c0828d591b5201e400480711c7e1224308402b800a006404f84370042046c0524021813e) (ReplayFast.packedGroup 4 0x33c03a402f84c6035a000c001175500b6000803880570004077402980022b82011c27700e9008661d8074803f40dc03a401d84c630c200dc0011bf5005e1318be2802700043f14011800239aa007c0011a2900360008dfe8017039403a4005800233746d080051b2900260008c96800b18f401b4001807a001402e85c9086e0f6484c8001043a1db46b087230c7a3e044e940058016001400882190026003400482ce801b002c22e84590432001412380130bce01a4024801108fe0e740d18047001a0084000800f14de0d5428c8d768027002c02380168017004c1ec800b0c021dcc3df8001008227dc04540138026002c0008041079d004e0058001086e01741ec90990115002e01e8219000a091c000801300160a0c1198116801700a41ce801d0096002c00d8219000a091c000801105b62e842bb8843003e008c1564029803a012c0058219000a091c0008013002227345a3828301ed008e0008ce90ad235aa00fc2210842099a00ec00b0036001410c8011059e0034087810680370ffc02e400b8016005e204805c801b001410c8247184602f2005c00b0002010400580010a6e044c045400b8016410c00d400b80020034165803b000a00440398025003a09fc79c800b0cca2e5c093400d843200140008011059e01741cf85cd004a)) (q (ReplayFast.packedGroup 3 0x34c2944003800a2e5c0fd81f10cca01c427f805d0a4601b40de8a71023e043c065804d0e16409458387f300a20b243ac802f1f5602d2000c00b000a003429783d9000601c408783570922009401e800101460ffc003400d80da01c431e8011001e053c006400b800a2e5c33284ff022201c40fd824700da002c16582bf0ffe0c240498f3900260074084802a80272d7c009806a801700145cb81fb00e206f408f863d001900260048070800b00540028091001602c4010857280170384002c005044e0174048865f004a00f400581c8800b01c40148091004600c400c801f022d00063318005000200b407687248063) (q (ReplayFast.packedGroup 2 0x8945bf804d0cde00240658355057a211a004c06d03ee01c431083650ed212440288027004a1074205801703de05bc0d1845d0215001e28f800880070014038870b00da18843328b9715e60c4c0de8115019607ec05b804d023e027400d8051066e00bc1554001800a000411f8111000614bc0018025007a) (ReplayFast.packedGroup 0 0x1418680050002044402e806d021e000c05d83570a3e191c003823f044e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28872 : (runProg 6 (evenMask 217) (s28872,get4 s28872 0) p28872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z5176 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6186,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2713 49),Z7056,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4422,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,(R Z5447 u106 106),Z1181,Z1181⟩,⟨(R u40 Z2034 40),Z6456,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3061 127),Z7253,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4860,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1421 90),(R Z5772 u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u48 Z2243 48),(R (R Z6745 u68 68) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7647,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z671,(R Z5013 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6890,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5350 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1901,(R Z6222 u116 116),Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7114,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4614,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1262 90),Z5615,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2083,Z6546,Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7321,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4880,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1471,(R Z5797 u106 106),Z1471,Z1471⟩,⟨Z2262,(R Z6781 u68 68),Z2262,Z2262⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z5035 u76 76),Z705,Z705⟩,⟨Z1754,Z6038,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6914 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3986 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R Z5371 u22 22) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,Z6274,Z1931,Z1931⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7158,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z291,(R Z4746 u76 76),Z291,Z291⟩,⟨(R u90 Z1326 90),Z5709,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2138,Z6612,Z2138,Z2138⟩,⟨(R u54 Z3192 54),Z7425,(R u54 Z3192 54),(R u54 Z3192 54)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4916 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5829,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2321 u47 47),(R Z6821 u68 68),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3372,(R Z7763 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z721,(R (R Z5080 u22 22) u86 86),Z721,Z721⟩,⟨Z1797,Z6088,Z1797,Z1797⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6974,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4254 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1075,Z1075⟩,⟨(R Z1972 u104 104),(R Z6338 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z7216,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4791 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,Z5751,Z1382,Z1382⟩,⟨(R Z2211 u47 47),(R Z6720 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3249 127),(R Z7465 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4964 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5954 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,(R (R Z6845 u68 68) u116 116),Z2358,Z2358⟩,Z3462⟩,⟨⟨(R u79 Z752 79),(R Z5141 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1823 40),Z6134,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2633 113),(R Z7006 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5186,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6194,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2743 113),(R Z7065 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4506,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5474 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2040 40),Z6476,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3089,(R Z7262 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z440 65),Z4866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z5778,Z1427,Z1427⟩,⟨(R u48 Z2248 48),(R Z6753 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3271 63),Z7656,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z683,(R Z5019 u76 76),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6000 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6897,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5355 u22 22) u86 86),Z917,Z917⟩,⟨Z1913,Z6244,Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z7120,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z262,(R Z4649 u106 106),Z262,Z262⟩,⟨(R u90 Z1268 90),(R Z5625 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2102,(R Z6558 u116 116),Z2102,Z2102⟩,⟨(R u63 Z3140 63),Z7339,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4886 u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,Z5804,Z1490,Z1490⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6785 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3324,(R Z7720 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z709,(R (R Z5040 u76 76) u106 106),Z709,Z709⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨(R u113 Z2529 113),Z6923,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1023,Z1023⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z6282 u116 116),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u49 Z2929 49),(R Z7164 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4758,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5715,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2145,Z6656,Z2145,Z2145⟩,⟨(R u122 Z3210 122),(R Z7431 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z569,(R (R (R Z4940 u22 22) u76 76) u86 86),Z569,Z569⟩,⟨Z1529,(R Z5838 u106 106),Z1529,Z1529⟩,⟨Z2339,(R (R Z6826 u68 68) u116 116),Z2339,Z2339⟩,⟨Z3380,(R Z7812 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5085 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z6102,Z1808,Z1808⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z6979 u116 116),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4267 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1145,Z1145⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,⟨(R u122 (R u90 Z3009 90) 122),Z7233,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z353,(R (R Z4796 u22 22) u86 86),Z353,Z353⟩,⟨Z1390,Z5756,Z1390,Z1390⟩,⟨Z2218,(R Z6726 u68 68),Z2218,Z2218⟩,⟨(R u127 Z3253 127),(R Z7585 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4983 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5962 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2362 48),(R (R Z6853 u68 68) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3467⟩,⟨⟨(R u79 Z757 79),Z5154,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨(R Z2645 u116 116),Z7027,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5324 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1881,Z6202,Z1881,Z1881⟩,⟨(R u54 Z2756 54),Z7102,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨Z218,Z4542,Z218,Z218⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5491 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6494,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R Z3097 u58 58),(R Z7280 u116 116),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4870,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5787,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u48 Z2254 48),(R Z6759 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3291 127),Z7673,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z5023 u76 76),Z690,Z690⟩,⟨Z1712,(R Z6014 u68 68),Z1712,Z1712⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6905,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z5361 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,Z6254,Z1920,Z1920⟩,⟨(R u127 Z2849 127),Z7131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1317 90),(R Z5636 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2122,Z6578,Z2122,Z2122⟩,⟨(R u127 Z3154 127),(R Z7350 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨Z1496,Z5814,Z1496,Z1496⟩,⟨Z2295,(R Z6806 u68 68),Z2295,Z2295⟩,⟨Z3328,Z7736,Z3328,Z3328⟩⟩,⟨⟨Z713,(R Z5050 u76 76),Z713,Z713⟩,⟨Z1782,Z6064,Z1782,Z1782⟩,⟨(R u113 Z2533 113),Z6934,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩⟩,⟨⟨⟨Z88,(R Z4078 u76 76),Z88,Z88⟩,⟨(R Z1045 u22 22),(R (R Z5380 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u54 Z1941 54),Z6308,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7185 u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4763,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,Z5722,Z1341,Z1341⟩,⟨Z2154,Z6676,Z2154,Z2154⟩,⟨Z3219,Z7444,Z3219,Z3219⟩⟩,⟨⟨Z580,(R (R (R Z4944 u22 22) u76 76) u86 86),Z580,Z580⟩,⟨Z1536,(R Z5844 u106 106),Z1536,Z1536⟩,⟨Z2345,(R Z6833 u68 68),Z2345,Z2345⟩,Z3420⟩,⟨⟨(R u79 Z744 79),(R Z5095 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z6110,Z1813,Z1813⟩,⟨(R u113 Z2577 113),(R Z6989 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3668⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4278 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1983 40),Z6428,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3025 63),Z7240,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4827,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1400,(R Z5761 u106 106),Z1400,Z1400⟩,⟨Z2225,(R Z6733 u68 68),Z2225,Z2225⟩,⟨(R u127 Z3257 127),Z7633,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4997 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5970 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2366,(R Z6869 u68 68),Z2366,Z2366⟩,Z3493⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5160,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1832,(R Z6158 u116 116),Z1832,Z1832⟩,⟨(R Z2670 u20 20),Z7042,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5343 u22 22) u86 86),Z864,Z864⟩,⟨Z1894,Z6214,Z1894,Z1894⟩,⟨(R u54 (R Z2776 u22 22) 54),Z7109,(R u54 (R Z2776 u22 22) 54),(R u54 (R Z2776 u22 22) 54)⟩⟩,⟨⟨(R u65 Z227 65),Z4570,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1251,Z5598,Z1251,Z1251⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6534,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u122 Z3110 122),Z7296,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z459,Z4875,Z459,Z459⟩,⟨Z1453,Z5793,Z1453,Z1453⟩,⟨Z2258,(R Z6767 u68 68),Z2258,Z2258⟩,⟨(R u127 Z3297 127),Z7688,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R (R Z5029 u76 76) u106 106),Z695,Z695⟩,⟨Z1736,Z6030,Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z6909,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z951 84),(R (R Z5365 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1925 40),Z6262,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2859,Z7141,Z2859,Z2859⟩⟩,⟨⟨Z282,(R Z4742 u76 76),Z282,Z282⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5672,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R Z2133 u106 106),Z6588,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7392 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z5821 u106 106),Z1503,Z1503⟩,⟨Z2312,(R (R Z6815 u68 68) u116 116),Z2312,Z2312⟩,⟨Z3355,Z7755,Z3355,Z3355⟩⟩,⟨⟨Z717,(R (R Z5076 u22 22) u86 86),Z717,Z717⟩,⟨Z1787,Z6072,Z1787,Z1787⟩,⟨(R u113 Z2537 113),(R Z6968 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R (R Z5384 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1957,Z6326,Z1957,Z1957⟩,⟨(R u113 Z2955 113),Z7193,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4787 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z5730,Z1356,Z1356⟩,⟨Z2191,(R Z6692 u116 116),Z2191,Z2191⟩,⟨(R u63 Z3237 63),Z7453,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z586,(R (R (R Z4949 u22 22) u76 76) u86 86),Z586,Z586⟩,⟨(R u90 Z1545 90),Z5854,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u48 Z2350 48),(R Z6839 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452⟩,⟨⟨(R u79 Z748 79),Z5137,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R Z6998 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4294 u22 22) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1162 88),(R (R Z5415 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z6436,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3050 127),(R Z7245 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4851,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5767,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2238,(R Z6739 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3261 127),Z7639,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5004 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1643 88),(R Z5984 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2384,(R (R Z6875 u68 68) u116 116),Z2384,Z2384⟩,Z3500⟩,⟨⟨(R u15 Z766 15),Z5169,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1836 40),Z6174,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2700,Z7047,Z2700,Z2700⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R Z5177 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6188,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2719 49),Z7057,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4446,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5452,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6460,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3062 127),(R Z7254 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4861 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5773 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2245,(R Z6748 u68 68),Z2245,Z2245⟩,⟨(R u63 Z3268 63),Z7648,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z677,(R (R Z5014 u76 76) u106 106),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5994 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2399 u106 106),Z6891,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5352 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1905,(R Z6224 u116 116),Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R Z7115 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4621 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),Z5617,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2084,Z6548,Z2084,Z2084⟩,⟨(R u63 Z3137 63),Z7332,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4881,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1478,(R Z5799 u106 106),Z1478,Z1478⟩,⟨Z2276,(R Z6782 u68 68),Z2276,Z2276⟩,⟨Z3320,(R Z7702 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z706,(R (R Z5036 u76 76) u106 106),Z706,Z706⟩,⟨Z1757,Z6040,Z1757,Z1757⟩,⟨(R u113 Z2525 113),Z6920,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5372 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u54 Z1932 54),Z6276,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2912,Z7159,Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),(R Z4748 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5710 u106 106),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2140,Z6616,Z2140,Z2140⟩,⟨(R u54 Z3197 54),Z7426,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4918 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5831,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2326,(R Z6823 u68 68),Z2326,Z2326⟩,⟨Z3373,Z7772,Z3373,Z3373⟩⟩,⟨⟨Z722,(R (R (R Z5081 u22 22) u86 86) u106 106),Z722,Z722⟩,⟨Z1798,(R Z6089 u116 116),Z1798,Z1798⟩,⟨(R u49 Z2544 49),Z6976,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4262 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5394 u22 22) u86 86),Z1129,Z1129⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6340 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u122 Z3002 122),Z7227,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,Z5753,Z1387,Z1387⟩,⟨(R Z2212 u47 47),(R Z6721 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3250 127),(R Z7480 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4965 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5956 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2359 48),(R Z6848 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩,⟨⟨(R u79 Z753 79),Z5148,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1824 40),Z6136,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2634 113),Z7012,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5192,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6196,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),Z7070,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4514,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5481 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6480,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3091,Z7268,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4867,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1429 84),Z5780,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2249 48),(R Z6754 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7657 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z686,(R Z5020 u76 76),Z686,Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6006 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6898 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R (R Z5356 u22 22) u86 86) u106 106),Z934,Z934⟩,⟨Z1917,Z6246,Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z7123,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z269,(R Z4653 u106 106),Z269,Z269⟩,⟨Z1277,Z5629,Z1277,Z1277⟩,⟨Z2107,(R Z6560 u116 116),Z2107,Z2107⟩,⟨(R u127 Z3151 127),(R Z7340 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4887 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1493,Z5805,Z1493,Z1493⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6788 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3325,Z7723,Z3325,Z3325⟩⟩,⟨⟨Z710,(R (R Z5041 u76 76) u106 106),Z710,Z710⟩,⟨(R Z1762 u106 106),Z6056,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),Z6927,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R (R Z5376 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u40 Z1937 40),(R Z6284 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2930 49),(R Z7167 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z298 u86 86),Z4760,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5716,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2147,Z6660,Z2147,Z2147⟩,⟨Z3213,Z7434,Z3213,Z3213⟩⟩,⟨⟨Z573,(R (R (R Z4941 u22 22) u76 76) u86 86),Z573,Z573⟩,⟨Z1530,(R Z5840 u106 106),Z1530,Z1530⟩,⟨Z2342,(R Z6829 u68 68),Z2342,Z2342⟩,⟨Z3412,Z7833,Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5086 u22 22) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1809,Z6104,Z1809,Z1809⟩,⟨(R u49 Z2551 49),Z6982,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3661⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4270 u22 22) u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1150 u24 24),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z1978 40),Z6418,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z7235 u116 116),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4797 u22 22) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1392,Z5758,Z1392,Z1392⟩,⟨Z2219,(R Z6727 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3254 127),(R Z7594 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z643,(R (R Z4984 u76 76) u106 106),Z643,Z643⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5964 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2363 48),(R Z6858 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3488⟩,⟨⟨(R u15 Z759 15),Z5156,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1829 40),Z6148,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2664,(R Z7028 u116 116),Z2664,Z2664⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5340 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6204,Z1886,Z1886⟩,⟨(R u54 Z2767 54),(R Z7104 u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨(R u65 Z221 65),Z4546,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z5492 u106 106),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6516,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u122 Z3100 122),(R Z7284 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4871,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1438 84),Z5788,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2255 48),(R Z6760 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3292 127),(R Z7675 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R Z5024 u76 76),Z691,Z691⟩,⟨Z1733,(R Z6016 u68 68),Z1733,Z1733⟩,⟨(R u49 Z2509 49),Z6906,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),(R (R Z5362 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,Z6256,Z1922,Z1922⟩,⟨(R u127 Z2850 127),Z7132,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4738 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5637 u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2125,Z6580,Z2125,Z2125⟩,⟨(R u127 Z3162 127),(R Z7359 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4897,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5817 u106 106),Z1497,Z1497⟩,⟨Z2300,(R Z6807 u68 68),Z2300,Z2300⟩,⟨Z3351,(R Z7738 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z714,(R Z5054 u76 76),Z714,Z714⟩,⟨Z1783,Z6066,Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6937,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4126 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R (R Z5381 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u54 Z1943 54),Z6310,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7190,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,Z5723,Z1343,Z1343⟩,⟨(R Z2157 u58 58),(R Z6678 u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u122 Z3222 122),Z7445,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z581,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z581,Z581⟩,⟨(R u90 Z1538 90),(R Z5845 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2347,(R Z6834 u68 68),Z2347,Z2347⟩,Z3434⟩,⟨⟨(R u79 Z745 79),Z5116,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z6112,Z1814,Z1814⟩,⟨Z2594,Z6993,Z2594,Z2594⟩,Z3670⟩⟩,⟨⟨⟨Z163,(R (R Z4282 u22 22) u86 86),Z163,Z163⟩,⟨(R u88 Z1158 88),(R (R Z5405 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,Z6430,Z2015,Z2015⟩,⟨(R u63 Z3031 63),Z7242,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4831 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1401,Z5762,Z1401,Z1401⟩,⟨Z2229,(R Z6736 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3258 127),Z7634,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5001 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,(R Z5978 u68 68),Z1629,Z1629⟩,⟨Z2367,(R Z6870 u68 68),Z2367,Z2367⟩,Z3495⟩,⟨⟨(R u15 Z763 15),Z5162,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1833,(R Z6160 u116 116),Z1833,Z1833⟩,⟨(R Z2671 u20 20),Z7043,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5344 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1896,Z6216,Z1896,Z1896⟩,⟨(R u54 (R Z2777 u22 22) 54),Z7110,(R u54 (R Z2777 u22 22) 54),(R u54 (R Z2777 u22 22) 54)⟩⟩,⟨⟨(R u65 Z232 65),Z4586,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1256 u26 26),Z5599,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u40 Z2049 40),Z6536,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u122 Z3113 122),Z7297,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z463,(R Z4876 u106 106),Z463,Z463⟩,⟨Z1456,Z5794,Z1456,Z1456⟩,⟨(R u48 Z2259 48),(R Z6768 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3299 127),Z7692,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,(R Z5030 u76 76),Z702,Z702⟩,⟨Z1737,Z6032,Z1737,Z1737⟩,⟨(R u49 Z2515 49),Z6911,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 (R u40 Z1927 40) 54),Z6264,(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z7142 u116 116),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨Z284,(R Z4743 u76 76),Z284,Z284⟩,⟨(R u90 Z1322 90),(R Z5691 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2134 u106 106),(R Z6590 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3166 127),Z7412,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4911 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5822 u106 106),Z1504,Z1504⟩,⟨Z2313,(R Z6818 u68 68),Z2313,Z2313⟩,⟨Z3357,(R Z7756 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z718,(R (R Z5077 u22 22) u86 86),Z718,Z718⟩,⟨Z1788,Z6080,Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z6971,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),(R (R Z5387 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1959,Z6330,Z1959,Z1959⟩,⟨(R u113 Z2958 113),Z7194,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4788 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R Z5733 u106 106),Z1364,Z1364⟩,⟨Z2193,(R Z6713 u68 68),Z2193,Z2193⟩,⟨(R u63 Z3238 63),Z7457,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z587,(R (R (R Z4950 u22 22) u76 76) u86 86),Z587,Z587⟩,⟨(R Z1550 u86 86),Z5868,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2351 48),(R Z6840 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3456⟩,⟨⟨(R u79 Z749 79),Z5138,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1819 40),Z6128,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2606 49),Z7001,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3697⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4302 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1167,(R (R Z5416 u22 22) u86 86),Z1167,Z1167⟩,⟨(R Z2027 u104 104),(R Z6438 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3051 127),Z7249,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4852 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5768 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2240,(R Z6740 u68 68),Z2240,Z2240⟩,⟨(R u127 Z3263 127),(R Z7640 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5007 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),(R Z5986 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2394,(R (R Z6878 u68 68) u116 116),Z2394,Z2394⟩,Z3503⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5172 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1837 40),Z6176,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u54 (R u49 Z2701 49) 54),Z7048,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5184,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6190,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),Z7058,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5457 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6472,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3063 127),Z7257,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1424 90),Z5776,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2246,(R Z6749 u68 68),Z2246,Z2246⟩,⟨(R u63 Z3269 63),(R Z7649 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z679,(R Z5015 u76 76),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5996 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6892,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z5353 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1906,Z6234,Z1906,Z1906⟩,⟨(R u127 Z2834 127),Z7118,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,Z4637,Z244,Z244⟩,⟨(R u90 Z1265 90),Z5622,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2086,Z6552,Z2086,Z2086⟩,⟨(R u63 Z3138 63),Z7333,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4882,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1481,(R Z5800 u106 106),Z1481,Z1481⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6783 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3321,Z7708,Z3321,Z3321⟩⟩,⟨⟨Z707,(R (R Z5037 u76 76) u106 106),Z707,Z707⟩,⟨(R Z1759 u106 106),Z6042,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2526 113),Z6921,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5373 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u54 Z1934 54),Z6278,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u49 Z2926 49),(R Z7160 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5712,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2141,(R Z6618 u116 116),Z2141,Z2141⟩,⟨(R Z3200 u58 58),Z7429,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4920 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5835,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2329,(R Z6824 u68 68),Z2329,Z2329⟩,⟨Z3375,(R Z7788 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z723,(R (R Z5082 u22 22) u86 86),Z723,Z723⟩,⟨Z1799,(R Z6090 u116 116),Z1799,Z1799⟩,⟨(R u49 Z2545 49),Z6977,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4263 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R Z5395 u22 22) u86 86),Z1141,Z1141⟩,⟨(R (R Z1974 u104 104) u118 118),Z6410,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z7228,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4793 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5754 u106 106),Z1388,Z1388⟩,⟨(R Z2214 u47 47),(R Z6722 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3251 127),(R Z7483 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4981 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2360 48),(R Z6851 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3464⟩,⟨⟨(R u79 Z754 79),Z5149,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1825 40),Z6138,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2635 113),(R Z7013 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5315 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z7077,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4526 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5488 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2042 40),(R Z6482 u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z3094 u58 58),(R Z7269 u116 116),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5782,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2252,(R Z6755 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3273 63),Z7662,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R Z5021 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6902,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R Z5358 u22 22) u86 86),Z935,Z935⟩,⟨Z1918,Z6248,Z1918,Z1918⟩,⟨(R u127 Z2846 127),Z7124,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4698,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,Z5630,Z1287,Z1287⟩,⟨Z2108,Z6570,Z2108,Z2108⟩,⟨(R u127 Z3152 127),Z7348,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4888 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1494,Z5808,Z1494,Z1494⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6789 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3326,(R Z7724 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z711,(R Z5044 u76 76),Z711,Z711⟩,⟨(R Z1763 u106 106),Z6058,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),Z6928,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4070 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5377 u22 22) u86 86),Z1038,Z1038⟩,⟨(R u54 (R u40 Z1938 40) 54),Z6298,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u49 Z2932 49),Z7177,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4761 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5717,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2149,(R Z6662 u116 116),Z2149,Z2149⟩,⟨(R u122 Z3215 122),Z7440,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z576,(R (R (R Z4942 u22 22) u76 76) u86 86),Z576,Z576⟩,⟨(R u90 Z1532 90),(R Z5841 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2343,(R Z6830 u68 68),Z2343,Z2343⟩,⟨Z3417,(R Z7837 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5087 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,Z6106,Z1810,Z1810⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6987,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3663⟩⟩,⟨⟨⟨Z146,(R (R Z4274 u22 22) u86 86),Z146,Z146⟩,⟨(R Z1153 u24 24),(R (R (R Z5400 u22 22) u86 86) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1980 40),Z6420,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3018,Z7238,Z3018,Z3018⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4798 u22 22) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1393,Z5759,Z1393,Z1393⟩,⟨Z2223,(R (R Z6728 u68 68) u116 116),Z2223,Z2223⟩,⟨(R u127 Z3255 127),(R Z7609 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4988 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5966 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2364 48),(R Z6859 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3489⟩,⟨⟨(R u15 Z760 15),Z5157,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1830 40),Z6154,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2668,(R Z7031 u116 116),Z2668,Z2668⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1891,Z6210,Z1891,Z1891⟩,⟨(R u54 Z2774 54),Z7107,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u65 Z225 65),Z4554,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,(R Z5493 u106 106),Z1247,Z1247⟩,⟨(R u40 Z2046 40),(R Z6522 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u122 Z3101 122),(R Z7287 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z5789 u106 106),Z1447,Z1447⟩,⟨Z2256,(R (R Z6761 u68 68) u116 116),Z2256,Z2256⟩,⟨(R u127 Z3294 127),Z7678,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z693,(R Z5026 u76 76),Z693,Z693⟩,⟨Z1734,(R (R Z6018 u68 68) u116 116),Z1734,Z1734⟩,⟨(R u49 Z2510 49),Z6907,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z949 84),(R (R Z5363 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1923,Z6258,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7133,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,(R Z4740 u76 76),Z275,Z275⟩,⟨(R u90 Z1319 90),Z5654,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2130 u106 106),Z6582,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),Z7365,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4901,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,(R Z5818 u106 106),Z1499,Z1499⟩,⟨Z2301,(R Z6808 u68 68),Z2301,Z2301⟩,⟨Z3352,Z7744,Z3352,Z3352⟩⟩,⟨⟨Z715,(R Z5055 u76 76),Z715,Z715⟩,⟨Z1785,Z6068,Z1785,Z1785⟩,⟨(R u113 Z2535 113),(R Z6943 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),(R (R Z5382 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u54 Z1944 54),Z6312,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7191,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4784 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1349,(R Z5725 u106 106),Z1349,Z1349⟩,⟨(R Z2162 u58 58),(R Z6680 u116 116),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3227 u118 118),Z7448,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z582,(R (R (R Z4946 u22 22) u76 76) u86 86),Z582,Z582⟩,⟨(R u90 Z1539 90),(R Z5846 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2348,(R Z6835 u68 68),Z2348,Z2348⟩,Z3437⟩,⟨⟨(R u79 Z746 79),(R Z5120 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R u49 Z2595 49),Z6996,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),(R (R Z5409 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z6432,Z2016,Z2016⟩,⟨(R u63 Z3037 63),Z7243,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4836,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1404,Z5765,Z1404,Z1404⟩,⟨Z2230,(R Z6737 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3259 127),Z7635,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5002 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z5980 u68 68),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2382,(R (R Z6871 u68 68) u116 116),Z2382,Z2382⟩,Z3496⟩,⟨⟨(R u15 Z764 15),Z5164,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,Z6170,Z1834,Z1834⟩,⟨(R Z2672 u20 20),Z7044,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1899,Z6218,Z1899,Z1899⟩,⟨(R u54 (R Z2778 u22 22) 54),Z7112,(R u54 (R Z2778 u22 22) 54),(R u54 (R Z2778 u22 22) 54)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4594 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u26 26),Z5600,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6538,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3122 u116 116),Z7302,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z466,Z4877,Z466,Z466⟩,⟨Z1465,Z5795,Z1465,Z1465⟩,⟨(R u48 Z2260 48),(R (R Z6776 u68 68) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3316 u112 112),Z7693,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z703,(R Z5033 u76 76),Z703,Z703⟩,⟨Z1750,Z6034,Z1750,Z1750⟩,⟨(R u49 Z2518 49),Z6912,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z5368 u22 22) u86 86),Z969,Z969⟩,⟨(R u40 Z1928 40),Z6270,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u54 (R u40 Z2871 40) 54),Z7147,(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨Z286,(R (R Z4744 u76 76) u106 106),Z286,Z286⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5701,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2135,(R Z6592 u116 116),Z2135,Z2135⟩,⟨Z3177,Z7423,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R Z4913 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5823,Z1510,Z1510⟩,⟨(R Z2318 u47 47),(R Z6819 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3359,Z7759,Z3359,Z3359⟩⟩,⟨⟨Z719,(R (R Z5078 u22 22) u86 86),Z719,Z719⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6972,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4178,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1072 u86 86),(R (R Z5388 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1968,Z6334,Z1968,Z1968⟩,⟨(R u122 Z2992 122),Z7197,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4789 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5736 u106 106),Z1366,Z1366⟩,⟨Z2203,(R Z6714 u68 68),Z2203,Z2203⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7458 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z588,(R (R (R Z4951 u22 22) u76 76) u86 86),Z588,Z588⟩,⟨Z1553,Z5934,Z1553,Z1553⟩,⟨(R u48 Z2352 48),(R Z6843 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3458⟩,⟨⟨(R u79 Z750 79),Z5139,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z6130,Z1821,Z1821⟩,⟨(R u49 Z2610 49),Z7004,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3703⟩⟩,⟨⟨⟨Z194,(R (R Z4306 u22 22) u86 86),Z194,Z194⟩,⟨Z1168,(R (R Z5417 u22 22) u86 86),Z1168,Z1168⟩,⟨(R Z2028 u104 104),(R Z6440 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),Z7251,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5769 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2241,(R Z6743 u68 68),Z2241,Z2241⟩,⟨(R u63 Z3265 63),Z7644,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5009 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),(R Z5988 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6884,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3505⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5173 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1838,Z6182,Z1838,Z1838⟩,⟨(R u54 (R u49 Z2706 49) 54),Z7049,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5185,Z811,Z811⟩,⟨(R (R Z1868 u68 68) u116 116),Z6192,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2739 113),Z7064,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4490,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5466 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6474,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3071,Z7261,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),Z4865,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1425 84),Z5777,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u48 Z2247 48),(R Z6752 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7655,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z682,(R Z5018 u76 76),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5998 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6896,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z5354 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1911,Z6242,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z7119,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R u90 Z1267 90),Z5623,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2095,Z6556,Z2095,Z2095⟩,⟨(R u63 Z3139 63),Z7338,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4884 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1482,(R Z5801 u106 106),Z1482,Z1482⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6784 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3322,(R Z7709 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z708,(R (R Z5039 u76 76) u106 106),Z708,Z708⟩,⟨(R Z1760 u106 106),Z6050,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2527 113),Z6922,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5374 u22 22) u86 86),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 Z1935 40),Z6280,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2927 49),Z7163,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4752 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5714,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2143,(R Z6620 u116 116),Z2143,Z2143⟩,⟨(R u122 Z3209 122),Z7430,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z567,(R (R (R Z4939 u22 22) u76 76) u86 86),Z567,Z567⟩,⟨(R u90 Z1527 90),Z5836,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2330,(R Z6825 u68 68),Z2330,Z2330⟩,⟨Z3378,(R Z7809 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5083 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,(R Z6092 u116 116),Z1800,Z1800⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6978,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4266 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R (R Z5396 u22 22) u86 86),Z1142,Z1142⟩,⟨(R (R Z1976 u104 104) u118 118),Z6414,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z7232,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z349,(R (R Z4794 u22 22) u86 86),Z349,Z349⟩,⟨Z1389,Z5755,Z1389,Z1389⟩,⟨Z2217,(R Z6725 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3252 127),Z7567,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4982 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5960 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2361 48),(R Z6852 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465⟩,⟨⟨(R u79 Z755 79),(R Z5150 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,Z6140,Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R Z7024 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5316 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z6200,Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R Z7079 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R Z5489 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2043 40),(R Z6484 u116 116),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z3095 u58 58),Z7279,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4869 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1433 90),Z5786,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u48 Z2253 48),(R Z6756 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7663,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z689,(R (R Z5022 u76 76) u106 106),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6012 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6904,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3559⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R Z940 u20 20),(R (R Z5360 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z6250,Z1919,Z1919⟩,⟨(R u127 Z2847 127),(R Z7125 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4733 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1315 90),(R Z5633 u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2121,Z6572,Z2121,Z2121⟩,⟨(R u127 Z3153 127),Z7349,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4891,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1495,Z5810,Z1495,Z1495⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6790 u68 68) u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3327,(R Z7727 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z712,(R Z5045 u76 76),Z712,Z712⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u113 Z2532 113),(R Z6929 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4074 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1044 u22 22),(R (R Z5379 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z6306,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7179,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),Z4762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1335 90),(R Z5718 u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2151,(R Z6664 u116 116),Z2151,Z2151⟩,⟨(R u122 Z3216 122),(R Z7441 u116 116),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z579,(R (R (R Z4943 u22 22) u76 76) u86 86),Z579,Z579⟩,⟨(R u90 Z1533 90),(R Z5842 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2344,(R Z6831 u68 68),Z2344,Z2344⟩,⟨Z3418,(R Z7843 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),Z5091,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,Z6108,Z1812,Z1812⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6988,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3665⟩⟩,⟨⟨⟨Z159,(R (R Z4276 u22 22) u86 86),Z159,Z159⟩,⟨(R Z1154 u24 24),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1981 40),Z6426,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3024 63),Z7239,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4806 u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1394,Z5760,Z1394,Z1394⟩,⟨Z2224,(R Z6731 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3256 127),(R Z7627 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4991 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R Z5968 u68 68),Z1606,Z1606⟩,⟨Z2365,(R (R Z6860 u68 68) u116 116),Z2365,Z2365⟩,Z3491⟩,⟨⟨(R u15 Z761 15),(R Z5158 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),Z6156,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2669 u20 20),Z7041,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5342 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,Z6212,Z1892,Z1892⟩,⟨(R u54 (R Z2775 u22 22) 54),Z7108,(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4562 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1248,(R Z5591 u106 106),Z1248,Z1248⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6524 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u122 Z3109 122),Z7295,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z455,Z4874,Z455,Z455⟩,⟨Z1452,Z5790,Z1452,Z1452⟩,⟨Z2257,(R Z6764 u68 68),Z2257,Z2257⟩,⟨(R u127 Z3295 127),(R Z7679 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R Z5027 u76 76),Z694,Z694⟩,⟨Z1735,(R (R Z6020 u68 68) u116 116),Z1735,Z1735⟩,⟨(R u49 Z2511 49),Z6908,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z5364 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨Z2855,(R Z7134 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z277,(R Z4741 u76 76),Z277,Z277⟩,⟨(R u90 Z1320 90),(R Z5656 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2131 u106 106),Z6584,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7374 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,(R Z5820 u106 106),Z1500,Z1500⟩,⟨Z2302,(R Z6810 u68 68),Z2302,Z2302⟩,⟨Z3353,(R Z7745 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z716,(R (R Z5075 u22 22) u86 86),Z716,Z716⟩,⟨Z1786,Z6070,Z1786,Z1786⟩,⟨(R u113 Z2536 113),Z6960,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1069,Z1069⟩,⟨Z1955,Z6318,Z1955,Z1955⟩,⟨(R u113 Z2952 113),Z7192,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4786 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,Z5729,Z1355,Z1355⟩,⟨Z2189,(R Z6690 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R Z7450 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,(R (R (R Z4947 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨Z1542,(R Z5850 u106 106),Z1542,Z1542⟩,⟨(R u48 Z2349 48),(R (R Z6836 u68 68) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3446⟩,⟨⟨(R u79 Z747 79),Z5122,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z6120,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4290 u22 22) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5411 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z6434,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3049 127),Z7244,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,Z4850,Z406,Z406⟩,⟨Z1413,Z5766,Z1413,Z1413⟩,⟨Z2236,(R Z6738 u68 68),Z2236,Z2236⟩,⟨(R u127 Z3260 127),Z7638,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5003 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z5982 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2383,(R Z6874 u68 68),Z2383,Z2383⟩,Z3498⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5165 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1835 40),Z6172,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2673 u20 20),Z7045,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5349 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1900,Z6220,Z1900,Z1900⟩,⟨(R u54 (R Z2779 u22 22) 54),Z7113,(R u54 (R Z2779 u22 22) 54),(R u54 (R Z2779 u22 22) 54)⟩⟩,⟨⟨(R u65 Z237 65),Z4610,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u26 26),(R Z5601 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u40 Z2053 40),Z6540,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u63 Z3127 63),(R Z7304 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,Z4878,Z472,Z472⟩,⟨Z1470,(R Z5796 u106 106),Z1470,Z1470⟩,⟨(R u48 Z2261 48),(R Z6780 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,(R Z7694 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z5034 u76 76),Z704,Z704⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨(R u49 Z2520 49),Z6913,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3911 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5370 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u54 Z1930 54),Z6272,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z7149 u116 116),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩⟩,⟨⟨Z288,(R Z4745 u76 76),Z288,Z288⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5708,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2137,Z6608,Z2137,Z2137⟩,⟨(R u54 Z3186 54),Z7424,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4914 u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5825,Z1516,Z1516⟩,⟨(R Z2319 u47 47),(R Z6820 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3366,(R Z7760 u116 116),Z3366,Z3366⟩⟩,⟨⟨Z720,(R (R Z5079 u22 22) u86 86),Z720,Z720⟩,⟨Z1796,Z6084,Z1796,Z1796⟩,⟨Z2541,Z6973,Z2541,Z2541⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4182,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),(R (R Z5389 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6336,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z7199 u116 116),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4790 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,Z5750,Z1381,Z1381⟩,⟨(R Z2210 u47 47),(R Z6719 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3248 127),Z7463,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R Z4959 u76 76) u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5942 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,(R Z6844 u68 68),Z2355,Z2355⟩,Z3460⟩,⟨⟨(R u79 Z751 79),Z5140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z6132,Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z7005,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4310 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,(R Z5436 u106 106),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6454,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3057 127),Z7252,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4859,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5771 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2242,(R Z6744 u68 68),Z2242,Z2242⟩,⟨(R u63 Z3266 63),Z7646,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,(R Z5012 u76 76),Z669,Z669⟩,⟨Z1655,(R Z5990 u68 68),Z1655,Z1655⟩,⟨(R (R Z2396 u106 106) u112 112),Z6889,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3517⟩,⟨⟨(R u79 Z786 79),(R Z5175 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1846,Z6184,Z1846,Z1846⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7050 u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28872 ok28872)
