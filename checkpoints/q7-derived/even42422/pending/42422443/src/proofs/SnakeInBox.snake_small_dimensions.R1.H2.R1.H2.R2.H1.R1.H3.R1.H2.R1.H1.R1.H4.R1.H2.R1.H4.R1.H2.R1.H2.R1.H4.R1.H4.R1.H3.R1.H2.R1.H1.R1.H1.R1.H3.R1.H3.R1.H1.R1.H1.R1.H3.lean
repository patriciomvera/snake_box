import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22523 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13086670888) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 3624239144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398294557) (lf 1004384090159480844) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020088513050675347548) (lf 9003056033251550101540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 81000834017446539126980612) (lf 1080973874818842696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 48933166964745) (lf 95661001654316) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1062972121162809418) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 14093582418) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 102258474024976) (lf 6107144219) (lf 6107144219)) (node (lf 62127843434569) (lf 1080980466318344236) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846266603) (lf 1099005860212703240) (lf 16846266603) (lf 16846266603)) (lf 3260753)) (node (node (lf 1368103) (lf 1080981565829988368) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364884) (lf 8855446071655795523656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 6567806583544469602324) (lf 16577896691) (lf 16577896691)) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 109964249595948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1531963) (lf 95662612267048) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983196) (lf 1004411578487455764) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007711) (lf 97867943788586) (lf 1007711) (lf 1007711))) (node (node (lf 13892968591) (lf 138546787221539) (lf 13892968591) (lf 13892968591)) (node (lf 99739700883462732043010058) (lf 5100699692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852564517) (lf 1098955282677071880) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 9003056051943247773766) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875817996) (lf 5100634128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 101553310987325458780586000) (lf 8265042160611307880494) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110016382146554406048989228) (lf 9002749775282748817420) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277145)) (node (node (lf 7046766601) (lf 85769960357916) (lf 7046766601) (lf 7046766601)) (node (lf 135804116164759) (lf 1135024762163740748) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 9003056024455457079316) (lf 68727329169461) (lf 68727329169461)) (lf 107212852920336))) (node (node (node (lf 11208351879) (lf 95668450787374) (lf 11208351879) (lf 11208351879)) (node (lf 516151) (lf 138546787024936) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 1062972118612672548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3187075) (lf 120958225186866) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1135023667417153620) (lf 12013723795) (lf 12013723795)) (node (lf 59928551710733) (lf 8053506092) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 1098968476816801800) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 221207) (lf 963865983540641808) (lf 221207) (lf 221207)) (node (lf 102157552558725185994768402) (lf 1080980466318344244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194347) (lf 108861046964236) (lf 16175194347) (lf 16175194347)) (lf 3490145)) (node (node (lf 7315234853) (lf 85767007666204) (lf 7315234853) (lf 7315234853)) (node (lf 103972048137830297584173128) (lf 9298140911126400680014) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 135805928259798) (lf 8707628904894762926116) (lf 135805928259798) (lf 135805928259798)) (lf 119859854393360))) (node (node (node (lf 10403029131) (lf 117660831105078) (lf 10403029131) (lf 10403029131)) (node (lf 118211393167559) (lf 963886874261880872) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929471083827036192) (lf 14966931530) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326221) (lf 114362497499206) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 131949449314339) (lf 14295408773) (lf 14295408773)) (node (lf 114912858267791) (lf 1135017065582231596) (lf 114912858267791) (lf 114912858267791)) (node (lf 108807751488355205353373736) (lf 13959299080) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162443)) (node (node (lf 319523) (lf 1080973869248479248) (lf 319523) (lf 319523)) (node (lf 48933972369429) (lf 7896134315027861192776) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161873) (lf 8117504218126684389388) (lf 7584161873) (lf 7584161873)) (lf 3244397)) (node (node (lf 1071952929991475342) (lf 1080949679992700956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139035) (lf 9298140915524447191126) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 7674737337554715590692) (lf 16980599027) (lf 16980599027)) (lf 954852741669879836)))) (node (node (node (node (lf 1138821) (lf 113262784528424) (lf 1138821) (lf 1138821)) (node (lf 1089973376418857106) (lf 113254932512808) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555767885) (lf 9396019212) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067180253) (lf 8560090982201348735014) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9463480452) (lf 113262784528460) (lf 9463480452) (lf 9463480452)) (node (lf 57729796874249) (lf 95662612267052) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 1099000918718709842) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 14764703832) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 116553870016528) (lf 10537361555) (lf 10537361555)) (node (lf 62127843434513) (lf 1080981565829988396) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 7453151215494289850380) (lf 16040943787) (lf 16040943787)) (lf 3195219)) (node (node (lf 126455515504802) (lf 123153356161040) (lf 126455515504802) (lf 126455515504802)) (node (lf 1761367) (lf 1135017065582624840) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 7674647256766074994708) (lf 16577880275) (lf 16577880275)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 116561319460908) (lf 2483101701) (lf 2483101701)) (node (lf 12550824091) (lf 1008901980485435432) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766869) (lf 1004423673115541524) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 7748542331546732412970) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 963883580894396494) (lf 5435957261) (lf 5435957261)) (node (lf 129207314800843) (lf 123151745187884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443613413) (lf 9932275720) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 1099005860212703320) (lf 3244337) (lf 3244337))) (node (node (lf 10537361557) (lf 119852807585808) (lf 10537361557) (lf 10537361557)) (node (lf 132506252353743) (lf 9298140893534214635566) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 6567806579146423091212) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)) (node (node (lf 102816082649227) (lf 85765531205660) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553853078) (lf 1135026961187029068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135041812513980628) (lf 91270471270436) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 13086588944))) (node (node (node (lf 13356032135) (lf 954870335063883822) (lf 13356032135) (lf 13356032135)) (node (lf 680003) (lf 1080973869248479272) (lf 680003) (lf 680003)) (node (lf 778327) (lf 11409285162) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 8117459203021131530290) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 1080981569252753494) (lf 14161436819) (lf 14161436819)) (node (lf 59929625468941) (lf 954865381221548076) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577781927) (lf 990883183660941320) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 86441664369572614215221262) (lf 95665565057040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410953392339) (lf 1135039055815114804) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 9395961868) (lf 16040943823) (lf 16040943823)) (lf 3228003)) (node (node (lf 3154468903) (lf 900805692481929244) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 7748434241857140441124) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 131954482479120))) (node (node (node (lf 13624270987) (lf 927843788759089210) (lf 13624270987) (lf 13624270987)) (node (lf 118210990497927) (lf 981902372551442472) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 14966997074) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 134153707094086) (lf 3490065) (lf 3490065))) (node (node (lf 5838921751) (lf 85764591550480) (lf 5838921751) (lf 5838921751)) (node (lf 131405532684431) (lf 119852807847980) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957033582820) (lf 15838576648) (lf 131957033582820) (lf 131957033582820)) (lf 3293515)) (node (node (lf 1368227) (lf 131948912148496) (lf 1368227) (lf 1368227)) (node (lf 64327672078421) (lf 927851482454802504) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192074449) (lf 9003001976861882023948) (lf 132507192074449) (lf 132507192074449)) (lf 3285391)) (node (node (lf 3154452497) (lf 7896161312436369653788) (lf 3154452497) (lf 3154452497)) (node (lf 9224371956933029675210) (lf 8855446081551400173658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 7748542328248197529636) (lf 16846315739) (lf 16846315739)) (lf 981891931620196380)))) (node (node (node (node (lf 1138823) (lf 131952334995496) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 123151745122344) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555702301) (lf 1004413776973873164) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980549869) (lf 134151559610406) (lf 16980549869) (lf 16980549869))) (node (node (lf 1171471) (lf 117660831105100) (lf 1171471) (lf 1171471)) (node (lf 128107132035271) (lf 981880382318559276) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 1099008066416705644) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 127558113624156) (lf 3309861) (lf 3309861))) (node (node (lf 14698111115) (lf 131948911853584) (lf 14698111115) (lf 14698111115)) (node (lf 62128917192781) (lf 119854821228588) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224444023324234301610) (lf 6272631652368769122316) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342675)) (node (node (lf 22542605918217) (lf 138546787581968) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426915254343) (lf 1008919572671742028) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 111060607123476) (lf 16309182643) (lf 16309182643)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 123156241842220) (lf 10000375941) (lf 10000375941)) (node (lf 16845856923) (lf 109955995041832) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 1004396186398179364) (lf 123709890928797) (lf 123709890928797)) (node (lf 137455464202462) (lf 1062942977796276266) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 1053955576127045770) (lf 102258474139692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892455) (lf 765702099425329160) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 10537312397) (lf 138546786959376) (lf 10537312397) (lf 10537312397)) (node (lf 131955422773448) (lf 113254932774964) (lf 131955422773448) (lf 131955422773448)) (node (lf 131957302051044) (lf 8707628891700623392780) (lf 131957302051044) (lf 131957302051044)) (lf 3244381)) (node (node (lf 1053944578863022218) (lf 954848888547016732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526426882133) (lf 138546787582028) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135041812513980628) (lf 8560036937906308562980) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 109964249595920))) (node (node (node (lf 79791760605864921497911300) (lf 116561319460916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1630279) (lf 119852807847976) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 11946156082) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 9002956961756329164850) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465157) (lf 1008926169741606947) (lf 29139004465157) (lf 29139004465157)) (node (lf 61028197556295) (lf 109956263641132) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642341) (lf 1062942977795899400) (lf 66528037642341) (lf 66528037642341)) (lf 3162439)) (node (node (lf 1237135) (lf 131948911951888) (lf 1237135) (lf 1237135)) (node (lf 8929206034056162730178) (lf 1008908577555447866) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 134149814779916) (lf 16040714415) (lf 16040714415)) (lf 3178857)) (node (node (lf 96218744414351) (lf 8043681221830785957916) (lf 96218744414351) (lf 96218744414351)) (node (lf 104575551798932480008470554) (lf 8855419056655101018196) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259417176) (lf 108862657576996) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 878297595318222876))) (node (node (node (lf 1155085) (lf 1008913531397734458) (lf 1155085) (lf 1155085)) (node (lf 8486430125394151096454) (lf 1008926169741606952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942115) (lf 14967079004) (lf 942115) (lf 942115)) (node (lf 3293461) (lf 120959835799626) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 927827290380009488) (lf 14429642899) (lf 14429642899)) (node (lf 8781650092566125265038) (lf 138546787221548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957033566408) (lf 114355115524104) (lf 131957033566408) (lf 131957033566408)) (lf 3408207)) (node (node (lf 29140078370853) (lf 1080977167783411728) (lf 29140078370853) (lf 29140078370853)) (node (lf 102762974726248130400632852) (lf 9298113886230101524552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507124990160) (lf 6125057704176870785044) (lf 132507124990160) (lf 132507124990160)) (lf 3178869)) (node (node (lf 7583670313) (lf 8043744272225569259548) (lf 7583670313) (lf 7583670313)) (node (lf 9224371956382669815962) (lf 1826879) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8707800041680603316260) (lf 16846119099) (lf 16846119099)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335435) (lf 95668450738220) (lf 1335435) (lf 1335435)) (node (lf 1387172460461588500) (lf 95661001654312) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 68725718556701) (lf 1004393986301149204) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 9002947947960004640806) (lf 1056891) (lf 1056891))) (node (node (lf 11745222795) (lf 123158389325900) (lf 11745222795) (lf 11745222795)) (node (lf 15570960585) (lf 1135002771930857516) (lf 15570960585) (lf 15570960585)) (node (lf 7852597349) (lf 9395339272) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 134155988795496) (lf 3309863) (lf 3309863))) (node (node (lf 51129237020685) (lf 3490021392) (lf 51129237020685) (lf 51129237020685)) (node (lf 53331750363153) (lf 131949449314348) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722466349) (lf 738667310608580620) (lf 62129722466349) (lf 62129722466349)) (lf 3490135)) (node (node (lf 57727112241161) (lf 85767007567900) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 116556286296140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 134150351650836) (lf 68727597867061) (lf 68727597867061)) (lf 3408255))) (node (node (node (lf 2617319431) (lf 131954482479148) (lf 2617319431) (lf 2617319431)) (node (lf 16980074653) (lf 119852807651368) (lf 16980074653) (lf 16980074653)) (node (lf 1008927827197329564) (lf 1004411579561197604) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034801) (lf 111062620389426) (lf 8658034801) (lf 8658034801))) (node (node (lf 10134659219) (lf 1008922875703066708) (lf 10134659219) (lf 10134659219)) (node (lf 59928820162635) (lf 116553870131244) (lf 59928820162635) (lf 59928820162635)) (node (lf 6912794663) (lf 90165859352584) (lf 6912794663) (lf 6912794663)) (lf 3408183)) (node (node (lf 990878240020267148) (lf 900815587817930768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728595) (lf 138546787221556) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 8117369110137863028748) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 24741897609229) (lf 1080949679992438812) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 8043744299713359953998) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 7305676355290286866468) (lf 8121147447) (lf 8121147447)) (lf 113262784528400))) (node (node (node (lf 5033271307) (lf 138551552344116) (lf 5033271307) (lf 5033271307)) (node (lf 98530627489893313900199942) (lf 138546787221544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800609) (lf 1099000916571226162) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 9003001997752602951730) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 119859854639194) (lf 10537312403) (lf 10537312403)) (node (lf 114912858300615) (lf 981894675969933356) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500509225) (lf 1044932977064558600) (lf 66527500509225) (lf 66527500509225)) (lf 3293511)) (node (node (lf 2214830097) (lf 927851479636181008) (lf 2214830097) (lf 2214830097)) (node (lf 8929206034056095482002) (lf 981894675969966152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584211049) (lf 7748542315054057996300) (lf 7584211049) (lf 7584211049)) (lf 3309929)) (node (node (lf 96218677297294) (lf 954848888547278876) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003542139091) (lf 1080980466855444564) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 127554355527716) (lf 8389615707) (lf 8389615707)) (lf 89620667269148))) (node (node (node (lf 42333143965709) (lf 963880284506996808) (lf 42333143965709) (lf 42333143965709)) (node (lf 48933703852103) (lf 1135030259721961512) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 15839518828) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 120960238452816) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 2953117712) (lf 1269787) (lf 1269787)) (node (lf 53331750412365) (lf 1080977167783411756) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 129749620555784) (lf 7315742763) (lf 7315742763)) (lf 3539279)) (node (node (lf 11074289796) (lf 116556286296080) (lf 11074289796) (lf 11074289796)) (node (lf 134704470319253) (lf 963880279473832008) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 8560027921910960783380) (lf 7852679251) (lf 7852679251)) (lf 3375481)) (node (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 1826824) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 1062939679261392932) (lf 68727329366109) (lf 68727329366109)) (lf 13086588968))))) (node (node (node (node (node (lf 155655) (lf 107214866432040) (lf 155655) (lf 155655)) (node (lf 102266595197074) (lf 102258474057768) (lf 102266595197074) (lf 102266595197074)) (node (lf 68725718605901) (lf 1004392886252634124) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025498824900700) (lf 9003074047650059616292) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 81000834017453136196747268) (lf 109964249989192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57729259986953) (lf 95661135872044) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 1099000918181838922) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 120960372670546) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 109955994943504) (lf 3959644179) (lf 3959644179)) (node (lf 44535523123217) (lf 116556286296108) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726091) (lf 1099008059235991560) (lf 15906726091) (lf 15906726091)) (lf 3293521)) (node (node (lf 30239724216359) (lf 1008926169741606928) (lf 30239724216359) (lf 30239724216359)) (node (lf 134154714497172) (lf 1008916275747618888) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846332147) (lf 8707628896098669903892) (lf 16846332147) (lf 16846332147)) (lf 3506553))) (node (node (node (lf 1089541) (lf 10939367468) (lf 1089541) (lf 1089541)) (node (lf 11585104751532957909034) (lf 927837185984806952) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890978005) (lf 1004413777510744084) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 8707664936990316838954) (lf 974959) (lf 974959))) (node (node (lf 927837190347636870) (lf 138551552344140) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 99740291179273090748661770) (lf 113254932578348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906709733) (lf 738671705165299720) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 8707809069770579001418) (lf 3326251) (lf 3326251))) (node (node (lf 10478164980977407000588) (lf 113254932512784) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101553901350691461298454544) (lf 9298059828740921819182) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110016824881924623630434348) (lf 6567788564747913576460) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3293529)) (node (node (lf 32438747504683) (lf 1134992876326158364) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108007568553951430) (lf 1008926169741606988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676543674628493180980) (lf 9003074038853966594068) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10939072528))) (node (node (node (lf 13355835527) (lf 95668450803758) (lf 13355835527) (lf 13355835527)) (node (lf 516143) (lf 1080966172666970152) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 1099000915631702052) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 127555295051826) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 59929625501773) (lf 138546787041324) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911047) (lf 801731996492808200) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 221199) (lf 981880382318559248) (lf 221199) (lf 221199)) (node (lf 102158438002440724053245970) (lf 981902372551442484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 111060070252556) (lf 16175194343) (lf 16175194343)) (lf 3514795)) (node (node (lf 7315234829) (lf 963856087936040988) (lf 7315234829) (lf 7315234829)) (node (lf 12691792317210438565960) (lf 8855446074954330406990) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70926621122665) (lf 9002776810074652622884) (lf 70926621122665) (lf 70926621122665)) (lf 123156241842192))) (node (node (node (lf 11476770955) (lf 123158389325878) (lf 11476770955) (lf 11476770955)) (node (lf 127007486189767) (lf 1008922871206674472) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101313244) (lf 13959422032) (lf 15101313244) (lf 15101313244)) (node (lf 3375377) (lf 13288276038) (lf 3375377) (lf 3375377))) (node (node (lf 954848892909928580) (lf 131954482544752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 131405532717255) (lf 113254932774956) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789404873) (lf 14093533192) (lf 132506789404873) (lf 132506789404873)) (lf 3195211)) (node (node (lf 352291) (lf 113254932774928) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 8043708267617806041160) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 8707800028486463782924) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3260781)) (node (node (lf 3154485289) (lf 85769960652828) (lf 3154485289) (lf 3154485289)) (node (lf 138003407855819) (lf 8855446079352376918102) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 891802892078989348) (lf 16980599019) (lf 16980599019)) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 117660831105064) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 116553870049320) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057749) (lf 14966423564) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599021) (lf 8707664934791293583398) (lf 16980599021) (lf 16980599021))) (node (node (lf 10470137994) (lf 116559171977292) (lf 10470137994) (lf 10470137994)) (node (lf 57730333745161) (lf 927837185984806956) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 127550328922200) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 15570108504) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 117653515862032) (lf 10537361547) (lf 10537361547)) (node (lf 53331750395977) (lf 117655797940268) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250187) (lf 8559955859918876213260) (lf 16846250187) (lf 16846250187)) (lf 3227987)) (node (node (lf 1035923583015338118) (lf 1135030259721961488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106587207) (lf 954876376337989708) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 801722103438393364) (lf 16577880243) (lf 16577880243)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 117660831105068) (lf 1409392645) (lf 1409392645)) (node (lf 16845856947) (lf 1080959575597105192) (lf 16845856947) (lf 16845856947)) (node (lf 121510733455517) (lf 1062972117538930708) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 936842186887659562) (lf 2056415) (lf 2056415))) (node (node (lf 5435957257) (lf 981897981551394894) (lf 5435957257) (lf 5435957257)) (node (lf 120410416439435) (lf 131948911951916) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676901) (lf 1044916484389896200) (lf 15906676901) (lf 15906676901)) (lf 3326257)) (node (node (lf 121506572230805) (lf 123151745122320) (lf 121506572230805) (lf 121506572230805)) (node (lf 132506252353737) (lf 109956263641140) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091621) (lf 7674611223571009454092) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 837765199679471754) (lf 837755296490553372) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 1080987063388209228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908754148) (lf 7674593222366639472676) (lf 138554908754148) (lf 138554908754148)) (lf 13086654480))) (node (node (node (lf 40133315338247) (lf 963877534318641198) (lf 40133315338247) (lf 40133315338247)) (node (lf 1630403) (lf 109959216431144) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 14966669354) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 9002902918560800620594) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 1080981571400237142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12249124504285802504204) (lf 1008908577555300396) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15503777959) (lf 1044926379994693640) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 1269911) (lf 1135002771930857488) (lf 1269911) (lf 1269911)) (node (lf 133605092925651) (lf 123151745384502) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 120955675049996) (lf 16040943791) (lf 16040943791)) (lf 3260771)) (node (node (lf 25841409253391) (lf 7600959364060951412764) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 8265105231896812109908) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 801730899531415588) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13087211536))) (node (node (node (lf 11476885643) (lf 954870335869190202) (lf 11476885643) (lf 11476885643)) (node (lf 127008023109831) (lf 1008923970718318632) (lf 127008023109831) (lf 127008023109831)) (node (lf 876645) (lf 778328) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 114362765934666) (lf 3178773) (lf 3178773))) (node (node (lf 1237139) (lf 85764859985936) (lf 1237139) (lf 1237139)) (node (lf 8781650092566125297862) (lf 123151745384492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992019110461640) (lf 16375513096) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342667)) (node (node (lf 1400995) (lf 954876376337989648) (lf 1400995) (lf 1400995)) (node (lf 51133264076821) (lf 7896161336625625464904) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057856721) (lf 8707908114877520871436) (lf 132507057856721) (lf 132507057856721)) (lf 3457393)) (node (node (lf 7583686697) (lf 8043735265026314502172) (lf 7583686697) (lf 7583686697)) (node (lf 8191345281055680184474) (lf 1008926171352268890) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 8707773020082839044132) (lf 16846315707) (lf 16846315707)) (lf 1008913529384468508)))) (node (node (node (node (lf 1204359) (lf 131954482479144) (lf 1204359) (lf 1204359)) (node (lf 1387137825643986964) (lf 131948911886376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 68725987057693) (lf 1004418175020449804) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 7748542329347709157414) (lf 16980549853) (lf 16980549853))) (node (node (lf 3154255887) (lf 119857706909772) (lf 3154255887) (lf 3154255887)) (node (lf 127557309112518) (lf 1008901980485435436) (lf 127557309112518) (lf 127557309112518)) (node (lf 8929278100447367282850) (lf 666609712007053320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 129757136912476) (lf 3326245) (lf 3326245))) (node (node (lf 14698373275) (lf 8053391376) (lf 14698373275) (lf 14698373275)) (node (lf 53331750395921) (lf 1080987063388209196) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941613) (lf 6567779557548658819084) (lf 1941613) (lf 1941613)) (lf 3490133)) (node (node (lf 57727112241189) (lf 85764860084252) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106488855) (lf 963886874261880908) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 123151745310764) (lf 11074117765) (lf 11074117765)) (node (lf 1126002723126591642) (lf 5100699688) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218653) (lf 1004400584444756004) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 1098971775352111146) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 113262784872526) (lf 5570207763) (lf 5570207763)) (node (lf 1053962173196812426) (lf 109955995058220) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449944167) (lf 801730896981164040) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 121506572181645) (lf 95661001654288) (lf 121506572181645) (lf 121506572181645)) (node (lf 131956429430990) (lf 116553870311476) (lf 131956429430990) (lf 131956429430990)) (node (lf 138554573168874) (lf 9002776796880513089548) (lf 138554573168874) (lf 138554573168874)) (lf 3277149)) (node (node (lf 3020251173) (lf 963856087935975452) (lf 3020251173) (lf 3020251173)) (node (lf 53332287348809) (lf 8043735292514105196622) (lf 53332287348809) (lf 53332287348809)) (node (lf 138554908639444) (lf 8707610890496253411364) (lf 138554908639444) (lf 138554908639444)) (lf 10939367440))) (node (node (node (lf 9740205152082650513412) (lf 117660831105076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 47834058006599) (lf 123151745384488) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827023) (lf 14966734898) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 990889780731117618) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 1008926174237950042) (lf 46732801187861) (lf 46732801187861)) (node (lf 43435743043599) (lf 927851479636181036) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528037642313) (lf 11945787400) (lf 66528037642313) (lf 66528037642313)) (lf 3211591)) (node (node (lf 1826967) (lf 8053489680) (lf 1826967) (lf 1826967)) (node (lf 8043744303020015894674) (lf 8265105217603160948794) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 7453376395475658784780) (lf 1974385) (lf 1974385)) (lf 3211625)) (node (node (lf 131403384971431) (lf 8265042150715703230492) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 8855446078252865290324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199448) (lf 111061680865316) (lf 13872528070710125199448) (lf 13872528070710125199448)) (lf 107212853116956))) (node (node (node (lf 15944059559947) (lf 109964249628744) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486466154191170060422) (lf 1135026961187029032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 15570108511) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 129755928952906) (lf 3326229) (lf 3326229))) (node (node (lf 14429642887) (lf 954848888546885648) (lf 14429642887) (lf 14429642887)) (node (lf 8781650092016033906830) (lf 963883575726948396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925227) (lf 1044949469739221000) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 88255274378863047984037892) (lf 113257751363600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12544308438262711230484) (lf 8043744296414825070664) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507124957392) (lf 6272631656766815633428) (lf 132507124957392) (lf 132507124957392)) (lf 3277173)) (node (node (lf 7583670289) (lf 8265105201110486532124) (lf 7583670289) (lf 7583670289)) (node (lf 1810525) (lf 14965997631) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 9002947946860493013028) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 2953117731)))) (node (node (node (node (lf 1597579) (lf 107214061027372) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578662) (lf 95661135872040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 68725718491165) (lf 1004400583371014164) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056887) (lf 1044926379995103270) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 131952334995532) (lf 13892706443) (lf 13892706443)) (node (lf 1663051) (lf 3624304684) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 76971719622664) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 134156257230956) (lf 3326247) (lf 3326247))) (node (node (lf 10477894764999764770828) (lf 3624239120) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 62127843385361) (lf 1135039055815114796) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792233005) (lf 8117306059743079727116) (lf 68726792233005) (lf 68726792233005)) (lf 3178841)) (node (node (lf 2751766537) (lf 981870486713860124) (lf 2751766537) (lf 2751766537)) (node (lf 103367511432038939215052822) (lf 1135023662652096588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306044981) (lf 7453376399873705295892) (lf 66528306044981) (lf 66528306044981)) (lf 3441023))) (node (node (node (lf 4764803079) (lf 10939727916) (lf 4764803079) (lf 4764803079)) (node (lf 2072733) (lf 123151745187880) (lf 2072733) (lf 2072733)) (node (lf 9298167940976811344028) (lf 1004413778584485924) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 114361155321906) (lf 8658034785) (lf 8658034785))) (node (node (lf 10403094675) (lf 1008922877850550356) (lf 10403094675) (lf 10403094675)) (node (lf 44535388921869) (lf 119852807667756) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 990882084149297160) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 270363) (lf 95662612267024) (lf 270363) (lf 270363)) (node (lf 50033618231379) (lf 1008919572671742004) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 8560090967907697573900) (lf 7584211023) (lf 7584211023)) (lf 3408225)) (node (node (lf 59926403964965) (lf 85769960390684) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769429) (lf 8265105228598277226574) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 7674611236765148987428) (lf 7986667575) (lf 7986667575)) (lf 116559171977232))) (node (node (node (lf 2885902347) (lf 10939367478) (lf 2885902347) (lf 2885902347)) (node (lf 98531217785703672605851654) (lf 954876376337989672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095537232) (lf 13288333382) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178765) (lf 9003056040948131495986) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 1080987066810892384) (lf 14295408787) (lf 14295408787)) (node (lf 131405666967755) (lf 1008916274136809516) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205487820840) (lf 1098976173398310920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342663)) (node (node (lf 6509830173) (lf 954873077803057168) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 1008916274136842312) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 9002920912068589207564) (lf 62129722695761) (lf 62129722695761)) (lf 3342697)) (node (node (lf 130853629149350) (lf 963856087936237596) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510733439131) (lf 9298239993616737894484) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 129753378816036) (lf 8389615675) (lf 8389615675)) (lf 107212853313564))) (node (node (node (lf 42334217707533) (lf 981894683016511560) (lf 42334217707533) (lf 42334217707533)) (node (lf 57729796874311) (lf 131949449314344) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 16375513183) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 127557308317776) (lf 3473693) (lf 3473693))) (node (node (lf 1946378259) (lf 95660598951952) (lf 1946378259) (lf 1946378259)) (node (lf 62127843434573) (lf 113257751363628) (lf 62127843434573) (lf 62127843434573)) (node (lf 8255266891) (lf 134148203937800) (lf 8255266891) (lf 8255266891)) (lf 3178833)) (node (node (lf 15302172834) (lf 1135023662652096528) (lf 15302172834) (lf 15302172834)) (node (lf 134705007206549) (lf 8265123239698251857992) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 8707601874500905631764) (lf 7852679219) (lf 7852679219)) (lf 3408249)) (node (node (lf 32439284441139) (lf 9298167905236374257692) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 122609103093768) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619436) (lf 1098968476817227812) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 95660598951971))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939367464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133053390676130) (lf 109955994976296) (lf 133053390676130) (lf 133053390676130)) (node (lf 51133398229021) (lf 1004396184787566604) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245805) (lf 97867675353126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85771370446980) (lf 1135017070347386952) (lf 85771370446980) (lf 85771370446980)) (node (lf 57730333810761) (lf 837765192095219756) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892515) (lf 122609505861712) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 129756465823826) (lf 3490079) (lf 3490079))) (node (node (lf 3959644171) (lf 5100601360) (lf 3959644171) (lf 3959644171)) (node (lf 62128917192783) (lf 1135023662652096556) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059)) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 1080983764853276688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1098999269653364884) (lf 1080973869785677896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 9002776801278559600660) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 872488965) (lf 13086851116) (lf 872488965) (lf 872488965)) (node (lf 11585104751532957909018) (lf 954858784151683112) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218715) (lf 1004418175557320724) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 9002812842170206535722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143082815497) (lf 954876381639639118) (lf 18143082815497) (lf 18143082815497)) (node (lf 99740291233316286277107722) (lf 116553870114860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443580645) (lf 747678904554258440) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 1044949469739286608) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875768844) (lf 116553870049296) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 123709085573321) (lf 954858786567913518) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824868412175078228012) (lf 8707610877302113878028) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3342681)) (node (node (lf 90068884478223274941366282) (lf 783712100156801052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917328870719638) (lf 1080983764853276748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 6272640672762163413028) (lf 139104664576213) (lf 139104664576213)) (lf 13086556176))) (node (node (node (lf 11208417415) (lf 837765199141748782) (lf 11208417415) (lf 11208417415)) (node (lf 581699) (lf 963880277192015912) (lf 581699) (lf 581699)) (node (lf 794719) (lf 11140849702) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 129754318340146) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 51132727140365) (lf 900822184887795756) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911015) (lf 11140382728) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 778267) (lf 1008901980485435408) (lf 778267) (lf 778267)) (node (lf 102158438020455122562727954) (lf 1008923970718318644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 114358605185036) (lf 16175194319) (lf 16175194319)) (lf 3539297)) (node (node (lf 59926403915789) (lf 85767007682588) (lf 59926403915789) (lf 59926403915789)) (node (lf 12691900407449987498068) (lf 1008919574282502222) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 70926621122649) (lf 97867541135396) (lf 70926621122649) (lf 70926621122649)) (lf 123158389325840))) (node (node (node (lf 13624254603) (lf 13087211574) (lf 13624254603) (lf 13624254603)) (node (lf 113812943986823) (lf 116556286296104) (lf 113812943986823) (lf 113812943986823)) (node (lf 123709958095056) (lf 14966980688) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408145) (lf 127556637229126) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 1135039060579942512) (lf 1237015) (lf 1237015)) (node (lf 113813078204559) (lf 116553870311468) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789388489) (lf 720904) (lf 132506789388489) (lf 132506789388489)) (lf 3244363)) (node (node (lf 417827) (lf 116553870311440) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 8265069196502723313736) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 1062926485121859596) (lf 132507192107241) (lf 132507192107241)) (lf 3309933)) (node (node (lf 3154485265) (lf 1134992876326453276) (lf 3154485265) (lf 3154485265)) (node (lf 120410684874907) (lf 1008923972329013334) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 8560181053094384680996) (lf 16980599003) (lf 16980599003)) (lf 963859940924637212)))) (node (node (node (node (lf 1335429) (lf 119859854393384) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 117653515894824) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 891789696731439116) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599005) (lf 9002812839971183280166) (lf 16980599005) (lf 16980599005))) (node (node (lf 85771370446980) (lf 116561319460940) (lf 85771370446980) (lf 85771370446980)) (node (lf 99135754527527676485877768) (lf 954858784151683116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 129757338239064) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 15838576728) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 119852807553040) (lf 14698127515) (lf 14698127515)) (node (lf 62127843418185) (lf 1008926169741606956) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (lf 3277139)) (node (node (lf 126455045701766) (lf 131949449314320) (lf 126455045701766) (lf 126455045701766)) (node (lf 65426915254355) (lf 963883575726948428) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315731) (lf 8560090972305744085012) (lf 16846315731) (lf 16846315731)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 119857706909740) (lf 2483134469) (lf 2483134469)) (node (lf 12550758555) (lf 95665565057064) (lf 12550758555) (lf 12550758555)) (node (lf 139103053766813) (lf 1099000914557960212) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8707800044979138199594) (lf 2023663) (lf 2023663))) (node (node (lf 82209907356971112272592904) (lf 1008919577168183374) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1053962173398212802) (lf 8053489708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443547813) (lf 1098959680723648520) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 10537361549) (lf 131948911886352) (lf 10537361549) (lf 10537361549)) (node (lf 1080987069898670280) (lf 954873077803057204) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399416036) (lf 765688908372852748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539291)) (node (node (lf 1053944579064422562) (lf 900805692213264412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332287348821) (lf 123153356161100) (lf 53332287348821) (lf 53332287348821)) (node (lf 138554908754132) (lf 747687704002871332) (lf 138554908754132) (lf 138554908754132)) (lf 13086670864))) (node (node (node (lf 40134926016521) (lf 1008913530592428078) (lf 40134926016521) (lf 40134926016521)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1062972119015325738) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 8117477217419641045042) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 117660831383638) (lf 1220629) (lf 1220629)) (node (lf 1695823) (lf 1080966172666970156) (lf 1695823) (lf 1695823)) (node (lf 1908841) (lf 1062940778772611080) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 1269903) (lf 113254932578320) (lf 1269903) (lf 1269903)) (node (lf 133605361361107) (lf 1008926169741606966) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911055) (lf 127552744914956) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 61026049810471) (lf 7822320292945868685340) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978123) (lf 963886876543598676) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515480) (lf 8560090981101837107236) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 138551552344080))) (node (node (node (lf 13624369291) (lf 963872585778118714) (lf 13624369291) (lf 13624369291)) (node (lf 118211393151111) (lf 1080981565829988392) (lf 118211393151111) (lf 118211393151111)) (node (lf 876647) (lf 1826904) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 115462277578826) (lf 3195157) (lf 3195157))) (node (node (lf 1237127) (lf 783712100156669968) (lf 1237127) (lf 1237127)) (node (lf 8191291231262545068174) (lf 131948912148524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 128108541542600) (lf 1062958370958917640) (lf 128108541542600) (lf 128108541542600)) (lf 3490125)) (node (node (lf 1466531) (lf 963883575726948368) (lf 1466531) (lf 1466531)) (node (lf 64327403610133) (lf 8265096218100487585864) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919587536) (lf 9003056020057410568204) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023)) (node (node (lf 7583686673) (lf 8265096193911231774748) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 936838888352776228) (lf 16846250203) (lf 16846250203)) (lf 1080971123422527516)))) (node (node (node (node (lf 1597575) (lf 13087211560) (lf 1597575) (lf 1597575)) (node (lf 1387172460461703204) (lf 8053424168) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 68725718556749) (lf 1062972117002059788) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980484317) (lf 8560199068592405823526) (lf 16980484317) (lf 16980484317))) (node (node (lf 5301739535) (lf 119859854393420) (lf 5301739535) (lf 5301739535)) (node (lf 13960290502) (lf 1080959575597105196) (lf 13960290502) (lf 13960290502)) (node (lf 1876069) (lf 738667307118723080) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 134155183489116) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 138546786926608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 62127843418129) (lf 123153356161068) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 90169349013516) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 2751782921) (lf 783712100156768284) (lf 2751782921) (lf 2751782921)) (node (lf 65426915254295) (lf 981901273039798348) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 9932832788) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 123158389325868) (lf 11074183301) (lf 11074183301)) (node (lf 1532061) (lf 116553870114856) (lf 1532061) (lf 1532061)) (node (lf 139103053717661) (lf 11006631972) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067569) (lf 9003074050948594499626) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570224147) (lf 963886881576763476) (lf 5570224147) (lf 5570224147)) (node (lf 8634058124478159274122) (lf 5100716076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 11006148616) (lf 7047274567) (lf 7047274567)) (lf 3506485)) (node (node (lf 14832345237) (lf 95661135872016) (lf 14832345237) (lf 14832345237)) (node (lf 1080987069898670280) (lf 119852807847988) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 138554371817700) (lf 97865930522636) (lf 138554371817700) (lf 138554371817700)) (lf 3293533)) (node (node (lf 3020251149) (lf 981870486713892892) (lf 3020251149) (lf 3020251149)) (node (lf 66526963769431) (lf 8265096221399022469198) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543)) (lf 13086851088))) (node (node (node (lf 9740205152083120300036) (lf 123158389325876) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 56630151028807) (lf 131948912148520) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843297) (lf 1004413779524010034) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1044932977064869938) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 1008926176385433690) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100949364644900102929465358) (lf 954873077803057196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 97862440861704) (lf 66528037642281) (lf 66528037642281)) (lf 3227975)) (node (node (lf 1826959) (lf 138546787024912) (lf 1826959) (lf 1826959)) (node (lf 8929188018558074372242) (lf 927851479636213832) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 7674737324360576057356) (lf 62129856946281) (lf 62129856946281)) (lf 3228009)) (node (node (lf 131403384971407) (lf 8855337961075482624028) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 1008922872817385556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 114360215797796) (lf 8389615731) (lf 8389615731)) (lf 900809546141335580))) (node (node (node (lf 42333143932939) (lf 927851487487967304) (lf 42333143932939) (lf 42333143932939)) (node (lf 8486466157489704943750) (lf 1080987063388209192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 15571083368) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 134153975529546) (lf 3375389) (lf 3375389))) (node (node (lf 1237141) (lf 1008892084880637968) (lf 1237141) (lf 1237141)) (node (lf 1712209) (lf 981897974504865836) (lf 1712209) (lf 1712209)) (node (lf 8255283307) (lf 1062963868517138440) (lf 8255283307) (lf 8255283307)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 963886874261880848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134705007206611) (lf 8265105225299742343240) (lf 134705007206611) (lf 134705007206611)) (node (lf 132506990739664) (lf 90169885884436) (lf 132506990739664) (lf 132506990739664)) (lf 3309941)) (node (node (lf 7583637521) (lf 8265123215508996046876) (lf 7583637521) (lf 7583637521)) (node (lf 53332555817045) (lf 122607492284424) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 990882084149723172) (lf 2072701) (lf 2072701)) (lf 10939105320)))) (node (node (node (node (lf 1335443) (lf 13086654508) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 837765192095219752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105181121531399715726983244) (lf 9932890132) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056863) (lf 1098969576328855590) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 131954482479180) (lf 11745222791) (lf 11745222791)) (node (lf 50033081294923) (lf 102258474123308) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852630117) (lf 1044912086343319560) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 7748542346939895201862) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 102258474057744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 62128917192721) (lf 138546787581996) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824881924623630630988) (lf 8560027917512914272268) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211609)) (node (node (lf 7046766629) (lf 1008892084880736284) (lf 7046766629) (lf 7046766629)) (node (lf 135804116164807) (lf 981902372551442508) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 9002947938064399990804) (lf 66528305913909) (lf 66528305913909)) (lf 3506559))) (node (node (node (lf 4765048839) (lf 13087211564) (lf 4765048839) (lf 4765048839)) (node (lf 16912957596) (lf 131948911951912) (lf 16912957596) (lf 16912957596)) (node (lf 1135030266232520860) (lf 1004418176631062564) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 115460666966066) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 59929625469003) (lf 123151745204268) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577798375) (lf 1044925280483049480) (lf 16577798375) (lf 16577798375)) (lf 3473719)) (node (node (lf 270359) (lf 927837185984806928) (lf 270359) (lf 270359)) (node (lf 63227623530515) (lf 963886874261880884) (lf 63227623530515) (lf 63227623530515)) (node (lf 7584210991) (lf 8707664920497642422284) (lf 7584210991) (lf 7584210991)) (lf 3440993)) (node (node (lf 59926403964941) (lf 1134992876326191132) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426865737) (lf 8265123242996786741326) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880279) (lf 765702102512386084) (lf 16577880279) (lf 16577880279)) (lf 116561319460880))) (node (node (node (lf 5033517067) (lf 113260637044790) (lf 5033517067) (lf 5033517067)) (node (lf 98531217821732469624815622) (lf 1080977167783411752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537184) (lf 14966898758) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 9003074055346641010738) (lf 3244301) (lf 3244301))) (node (node (lf 10537312389) (lf 1080987068958376032) (lf 10537312389) (lf 10537312389)) (node (lf 114912858300559) (lf 1080973869248479276) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807456308923179341512744) (lf 13288128520) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375433)) (node (node (lf 6509830161) (lf 981894675969933328) (lf 6509830161) (lf 6509830161)) (node (lf 51133264076883) (lf 1080973869248512072) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584194665) (lf 7748569336651822268428) (lf 7584194665) (lf 7584194665)) (lf 3178861)) (node (node (lf 130853629149326) (lf 981870486714155036) (lf 130853629149326) (lf 130853629149326)) (node (lf 138003542139083) (lf 8265123247394833252438) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 134151425392676) (lf 8255332443) (lf 8255332443)) (lf 927831143905607708))) (node (node (node (lf 42334217805837) (lf 1008916278633300040) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535120453641) (lf 1135039055815114792) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 16376389748) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 129756331606096) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 3489988624) (lf 1946378251) (lf 1946378251)) (node (lf 44535523155985) (lf 963886874261880876) (lf 44535523155985) (lf 44535523155985)) (node (lf 7181262891) (lf 1098999263142838280) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 125355399856260) (lf 981902372551442448) (lf 125355399856260) (lf 125355399856260)) (node (lf 134155184283858) (lf 8855419050058031251528) (lf 134155184283858) (lf 134155184283858)) (node (lf 7718199347) (lf 6567788569145960087572) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 32439150206995) (lf 95660598984744) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133398294605) (lf 127550328922120) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227619420) (lf 9003001990056021557284) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 95668450738216))))) (node (node (node (node (node (lf 1106053) (lf 13086851112) (lf 1106053) (lf 1106053)) (node (lf 133052920774802) (lf 5100634152) (lf 133052920774802) (lf 133052920774802)) (node (lf 68725718605853) (lf 1004400582834143244) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 7453286337776762372134) (lf 16980599029) (lf 16980599029))) (node (node (lf 85771370446980) (lf 113260637044812) (lf 85771370446980) (lf 85771370446980)) (node (lf 48933703852041) (lf 900815587817930796) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990891) (lf 1062972121699680338) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 134154512400466) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 113254932480016) (lf 6107389979) (lf 6107389979)) (node (lf 53331750412305) (lf 1008923970718318636) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 95668720124038) (lf 1080987063388209168) (lf 95668720124038) (lf 95668720124038)) (node (lf 134155184283796) (lf 9298239987019668127816) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443662515) (lf 97866467393556) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 113262784528428) (lf 1409359877) (lf 1409359877)) (node (lf 12550824107) (lf 963865983540641832) (lf 12550824107) (lf 12550824107)) (node (lf 123709890977949) (lf 122605479329812) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 129753781469226) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 954876383787122766) (lf 1140957193) (lf 1140957193)) (node (lf 99740291233317385788735498) (lf 119852807651372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241445) (lf 801722100888010760) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 1098999263142838360) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 117653515894800) (lf 86322065875085) (lf 86322065875085)) (node (lf 132505178595529) (lf 8265123225404600696878) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016824881924623227781164) (lf 9002758782482003574796) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3359067)) (node (node (lf 90068884532266470469812234) (lf 85765396987932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1108007568553951382) (lf 119854821228620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664461525) (lf 6567788577942053109796) (lf 139104664461525) (lf 139104664461525)) (lf 10939105296))) (node (node (node (lf 13355901063) (lf 107214061273134) (lf 13355901063) (lf 13355901063)) (node (lf 614467) (lf 1008916274136809512) (lf 614467) (lf 614467)) (node (lf 778331) (lf 14966636582) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 134152364916786) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 59928820162573) (lf 102259682132012) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 91265370996744) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 778263) (lf 1080959575597105168) (lf 778263) (lf 778263)) (node (lf 102158438020456222074355730) (lf 1008926169741606964) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 115458116829196) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 1433647) (lf 837755297698627612) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498056) (lf 9298167932724164952142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528306077785) (lf 7305712384087305895972) (lf 66528306077785) (lf 66528306077785)) (lf 131952334995472))) (node (node (node (lf 11476787339) (lf 102265520750650) (lf 11476787339) (lf 11476787339)) (node (lf 127008023060679) (lf 1135023662652096552) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101313232) (lf 14093639762) (lf 15101313232) (lf 15101313232)) (node (lf 3457297) (lf 129755660517446) (lf 3457297) (lf 3457297))) (node (node (lf 3691175955) (lf 138551552344184) (lf 3691175955) (lf 3691175955)) (node (lf 131405532717199) (lf 117653516156972) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992019110461640) (lf 15570108424) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260747)) (node (node (lf 1351843) (lf 123151745384464) (lf 1351843) (lf 1351843)) (node (lf 64327135158293) (lf 8855365006862502707272) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107217) (lf 1098955282677694476) (lf 132507192107217) (lf 132507192107217)) (lf 3342701)) (node (node (lf 7583686701) (lf 7896134290838605381660) (lf 7583686701) (lf 7583686701)) (node (lf 138003407855771) (lf 9298167937122211463254) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 8707755005684329529380) (lf 16980598971) (lf 16980598971)) (lf 963877533110681628)))) (node (node (node (node (lf 1597573) (lf 123158389325864) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 119852807585832) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057741) (lf 909804095509356556) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527069) (lf 127554489745446) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10470137988) (lf 117658683621452) (lf 10470137988) (lf 10470137988)) (node (lf 12101532535098593320968) (lf 963865983540641836) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990819) (lf 134155384815704) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 16375513176) (lf 3260709) (lf 3260709))) (node (node (lf 12550627467) (lf 123151745089552) (lf 12550627467) (lf 12550627467)) (node (lf 44535388905489) (lf 1080983764853276716) (lf 44535388905489) (lf 44535388905489)) (node (lf 15772246187) (lf 6125057699778824273932) (lf 15772246187) (lf 15772246187)) (lf 3293523)) (node (node (lf 2751782949) (lf 1135039055815114768) (lf 2751782949) (lf 2751782949)) (node (lf 48934106587159) (lf 981897974504865868) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315699) (lf 8707664924895688933396) (lf 16846315699) (lf 16846315699)) (lf 3441021))) (node (node (node (lf 2483200005) (lf 123151745122339) (lf 2483200005) (lf 2483200005)) (node (lf 16845856939) (lf 1135002771930857512) (lf 16845856939) (lf 16845856939)) (node (lf 139103322218709) (lf 1004393987374891044) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 9002947950159027896362) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 981897982089117834) (lf 138546787024940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1099008067021611172) (lf 747687700647411720) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375413)) (node (node (lf 14832345243) (lf 8053424144) (lf 14832345243) (lf 14832345243)) (node (lf 123159329751240) (lf 1135017065582231604) (lf 123159329751240) (lf 123159329751240)) (node (lf 1135039063399416036) (lf 8560054939110678544396) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178845)) (node (node (lf 1053937981793255562) (lf 85767007600668) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106603593) (lf 1135030259721961548) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706416615636) (lf 8117315080136474017828) (lf 134706416615636) (lf 134706416615636)) (lf 107214866432016))) (node (node (node (lf 9740205138888510980100) (lf 107214061633582) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1728707) (lf 116553870311464) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 11945893938) (lf 1827035) (lf 1827035)) (node (lf 3457287) (lf 9002947954557074407474) (lf 3457287) (lf 3457287))) (node (node (lf 29139004465171) (lf 1135024766928781398) (lf 29139004465171) (lf 29139004465171)) (node (lf 44535523106831) (lf 102262634922028) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528037642343) (lf 1098969576328445960) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 1826971) (lf 116553870114832) (lf 1826971) (lf 1826971)) (node (lf 133605361377491) (lf 981886979388571706) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 129751768203276) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 91277957943849737030778894) (lf 7896107269240841109532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398212635) (lf 8265123246295321624660) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164312) (lf 8707664933691781955620) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 107212853018652))) (node (node (node (lf 13624500363) (lf 963877535123947578) (lf 13624500363) (lf 13624500363)) (node (lf 8486466157489772093634) (lf 117655797940264) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 942183) (lf 14764728412) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 13556711498) (lf 3227925) (lf 3227925))) (node (node (lf 1761431) (lf 900805692213133328) (lf 1761431) (lf 1761431)) (node (lf 8781650092566125297806) (lf 8053686316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957033582792) (lf 1098987168514752520) (lf 131957033582792) (lf 131957033582792)) (lf 3359055)) (node (node (lf 1351717) (lf 1008919572671741968) (lf 1351717) (lf 1351717)) (node (lf 64327672045589) (lf 954873080219074632) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507124990184) (lf 9003074034455920082956) (lf 132507124990184) (lf 132507124990184)) (lf 3539315)) (node (node (lf 3020234769) (lf 9298113862040845713436) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956933029609626) (lf 1135039055815180400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 8560226089090658467876) (lf 16846250171) (lf 16846250171)) (lf 107212853674012)))) (node (node (node (node (lf 1204363) (lf 138551552344104) (lf 1204363) (lf 1204363)) (node (lf 1387172460461703188) (lf 138546786959400) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51132995575837) (lf 1004392886789505044) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054703836) (lf 8560226090190170095654) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5301985295) (lf 123156241842252) (lf 5301985295) (lf 5301985295)) (node (lf 15570903238) (lf 95665565057068) (lf 15570903238) (lf 15570903238)) (node (lf 7315726437) (lf 765688905285599240) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 129757942218856) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 95660598984720) (lf 1286173) (lf 1286173)) (node (lf 62128917192777) (lf 1135030259721961516) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930605) (lf 7674584201973245181964) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 7046766631) (lf 85765396955164) (lf 7046766631) (lf 7046766631)) (node (lf 47834326425623) (lf 1008922871206674508) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 129752305074196) (lf 68727597867093) (lf 68727597867093)) (lf 3383707))) (node (node (node (lf 1105927) (lf 131952334995500) (lf 1105927) (lf 1105927)) (node (lf 2072763) (lf 117653515960360) (lf 2072763) (lf 2072763)) (node (lf 1135030266232520916) (lf 14966620196) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067553) (lf 108863597101106) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570453523) (lf 981901280086278228) (lf 5570453523) (lf 5570453523)) (node (lf 51132727140427) (lf 113254932594732) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047274535) (lf 936838887815544840) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 14832345229) (lf 837765192095219728) (lf 14832345229) (lf 14832345229)) (node (lf 131956429430984) (lf 123151745384500) (lf 131956429430984) (lf 131956429430984)) (node (lf 138554573168868) (lf 801717705391882252) (lf 138554573168868) (lf 138554573168868)) (lf 3318163)) (node (node (lf 7315234859) (lf 1008892084880769052) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882121) (lf 9298113889528636407886) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 6567806592340562624548) (lf 8121147479) (lf 8121147479)) (lf 113260637044752))) (node (node (node (lf 2885787659) (lf 131954482479156) (lf 2885787659) (lf 2885787659)) (node (lf 98531217821735768226848834) (lf 8053686312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 70925010313305) (lf 1004418177570586674) (lf 70925010313305) (lf 70925010313305)) (node (lf 3293449) (lf 1098976173398622258) (lf 3293449) (lf 3293449))) (node (node (lf 10182981059645083369476) (lf 1080983770423492698) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100949364644900102929432590) (lf 963880277192015916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129453998121) (lf 990889780730806280) (lf 62129453998121) (lf 62129453998121)) (lf 3260743)) (node (node (lf 122056126677134) (lf 109956263641104) (lf 122056126677134) (lf 122056126677134)) (node (lf 8929206032956583854226) (lf 954873077803089992) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584211053) (lf 7748524300655548481548) (lf 7584211053) (lf 7584211053)) (lf 3260777)) (node (node (lf 131403384938639) (lf 927827290380402716) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439179) (lf 9298167936022699835476) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 11006574628) (lf 8389615723) (lf 8389615723)) (lf 900827138327379996))) (node (node (node (lf 24740957921293) (lf 954873085252239432) (lf 24740957921293) (lf 24740957921293)) (node (lf 1646665) (lf 123153356161064) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 15838576735) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 13959364688) (lf 3391773) (lf 3391773))) (node (node (lf 1228948) (lf 1080949679992307728) (lf 1228948) (lf 1228948)) (node (lf 44535523156041) (lf 1008919572671741996) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742795) (lf 127550328864776) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 88255274414894044026257412) (lf 1080980466318344208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510330785941) (lf 8855401035659521736776) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 738671708655091732) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 1369155862459154472) (lf 8855419025868775440412) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 53332555817037) (lf 778248) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 1044925280483475492) (lf 68727732084845) (lf 68727732084845)) (lf 4496654376)))) (node (node (node (node (lf 1597587) (lf 109962102112300) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503480342) (lf 900815587817930792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105180088500219139439820828) (lf 14966489108) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007735) (lf 9003056034351061729318) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 13087211596) (lf 13892706439) (lf 13892706439)) (node (lf 99740291233317385855918146) (lf 109955995041836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315693605) (lf 1062926485121237000) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 8707773038774536716358) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875818004) (lf 109955994976272) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 101553901350691461298487368) (lf 954858784151732270) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630630956) (lf 8707601870102859120652) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3227993)) (node (node (lf 57727112224777) (lf 1080949679992406044) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211661586583) (lf 1008923970718318668) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300533) (lf 1098959680724205588) (lf 68727329300533) (lf 68727329300533)) (lf 3539327))) (node (node (node (lf 79187223900077411688054791) (lf 138551552344108) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 516155) (lf 8053489704) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 122606553071652) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 11946098738) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 116561319755860) (lf 14161191059) (lf 14161191059)) (node (lf 51132458688525) (lf 131948911968300) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638257863) (lf 1062939679260966920) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 778273) (lf 954858784151683088) (lf 778273) (lf 778273)) (node (lf 102158438020456222141603906) (lf 1008922871206674484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 9002812825677532119052) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 3020201997) (lf 783712102170083356) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769417) (lf 8855419053356566134862) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8560054952304818077732) (lf 16577781975) (lf 16577781975)) (lf 117660831105040))) (node (node (node (lf 9597722763) (lf 116559171977270) (lf 9597722763) (lf 9597722763)) (node (lf 98531217821735768159698950) (lf 1135020364117164072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471084095471648) (lf 13556768842) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 111063962566726) (lf 3293453) (lf 3293453))) (node (node (lf 14295474325) (lf 123158389522528) (lf 14295474325) (lf 14295474325)) (node (lf 131405666967751) (lf 109959216431148) (lf 131405666967751) (lf 131405666967751)) (node (lf 108807751456828358694338600) (lf 13556596744) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490121)) (node (node (lf 303139) (lf 1008916274136809488) (lf 303139) (lf 303139)) (node (lf 64327403610195) (lf 1135017065582264392) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584194641) (lf 936825694213242892) (lf 7584194641) (lf 7584194641)) (lf 3195245)) (node (node (lf 130853629116558) (lf 1008892084881031196) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733373595) (lf 8855419057754612645974) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 7453376408669798318116) (lf 8255135803) (lf 8255135803)) (lf 927848736091652124))) (node (node (node (lf 80999653353768227677749252) (lf 1008916280780783688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57730333745223) (lf 138546787581992) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 134154378182736) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 3624206352) (lf 3959660571) (lf 3959660571)) (node (lf 53331750412361) (lf 1008922871206674476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960235) (lf 1062977062656868360) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 125355399856260) (lf 1008923970718318608) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960574963860) (lf 981894677983346760) (lf 120960574963860) (lf 120960574963860)) (node (lf 111830139851395719213236274) (lf 8560036929110215540756) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3449251)) (node (node (lf 63225878454323) (lf 3490021416) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605909) (lf 134155384815624) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227553884) (lf 8707908128071660404772) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 95662008287272))))))
set_option maxRecDepth 524288 in
private def p22523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1e3a384728d0b1d3c239464f8e9a11ca0a4c6850291192e3438148807f193c01f40058c960012323c647000918fe31f8004844b08fc11243d3888e0f4a1ccc44907310e6e224839a85af112c16b42a1848e0a82152c24705490a7e123829e868b09241a2445d888a117222dc44508b53b662278ed888cf11342334f3588a23cd27adc16b1eb53d561278f5482f3059c0bc4f2582ba3c92798c4fd1e613c4e1268f129e2b093478a4f1b8b223c6a785c24d1e153ba624f8ee89e1308fc7844ed782ce3b5a786c24d1e193c061228f008dd3129c3744f8d806a3b2a0bdc16702f50bce22982f2835705ac0d541af82d606ba0d6c16b03590fa622783e8856b093415a42af849a0aba156c24d055916ce0b685b285db114c17642eb88a60baa178c45305e10d461278350831b05a40c6418982d206220d8c16b0361080e0b68202840f05b41034359849e0d621a9c24f06a5061e0b4818684e7092c13943ab88a20eaa1d4c45107510e9e22883a6840b05b4102420982da082213ac24b04e909c6125827084df092c13742b1849a0ac2159c24d05650d5e1278356874711441d143a588a20e921f8c44f07e10fb622783ec87d7113c1f543ef889e0fba232c44d08c93de61258f789eb312ac78b4f53849e3d4a7a3c16b1e8d12462488f589e0712b40be4aad82da3c0a293c1690a4d28fe2a3857292a72ab451f81ef12a53e2e0c3818d098a07727c4ceb9031a130414b46838d0605227c3c4a509d23e1624085aa9f0703bc07b47198e861c6235dc77f0d753e062a3856e9eff14a429584929db3044476c4f7d80920a5a7bdc63103ae055a7bcc049099609d27bbc09d013200827bac00f08f63b026cac483002a062a231c42f08c51a9618886a49b2736541af836d1b25365674083671b293d760778f5c9ee718ec1dd840d1eca3dc60ad8745023e19fe367867e9edf041c2ef833b07a5118622284609edb0eec1d88a6a9ed713042764f698a86150424945c982b61034222863b1e4e17247b3c73d0efb1dfc3be4f65888a056c206845c9ec713042744f619b323a3c1b08e869ebf093c1c14f5d88a216fc13383a89eb7093428784929eb3120c00a818c9eaf113423146a38d9a1a8a7aac0bf06ad3d4e227845106a13d4626484c50c610d5612780bf06a93d3e12783549e9b12d401d8f4b89be014c3acc7590caf1cdc32b4f4982d213040c44f478a1e01bc0d84f458c6616642fe417f82ce12b40bf4f438a9e152c2494f4182c6015c0d344678656119a79fc299052e0b7c13a4f3d92ae272403b8ad09d173a2c1418e629e77352c6a782bd1a853ce616282bb1ce13cde666819719fd3cd607783a69d270afc7494f33829603da798c16300ba069a797c5ad0b0a0dfa338c7370ce105e601981789e5b12a430885aa8ce71b343394f2b88fe12042f94f2988ee11e42f94eb989963ae2793c3bb08b93c96222863d063a117a791c4a70946376a356c6ad0cd53c86125845308a209d2356c7850d5905f60b3803502f93c7e78f84a1093e3a6a78fcddb093a377278ec19b032a36a278dc0c906b10876120821c9e33092c02180a104e93c5e0198ec09e2b01941574f13821a042c15746a5863a0c144b146778f2e1a9208ec44508be04742f1c73b0bc31e3433b408f8bc61784249408b81160024047418b82d2062a786c06505613ae60b48eb89cfb39f47868e6a9e2312942744f0f82020f52786c2c11a893c2e03282b28e831d0c3a04f098bbe041c1124f078bde15043184f05889a10c42314f038b2203241034f01897200f412e4eff80a2194e34587870ca53bf62a385709df700c40434ef98022021a77bc0b30422035a77ac0310262023a779c0310266021a778c19f02e53bbe2fc82c90a493bb630a85329dd706740d9817286df17e41b785a29dd3057c01681c502ed3b9e27b85209dcb08b40ab47618eee1d82771c19d02e53b862b286309dbf128410881768d03056c0a4845d0d021e5c39c46658f161e3433246e182921ca43c686828cb71b843c2865a9dbb15142b84edb8a8e077a76cc5e507d93b5e253817a993f3b5c0e081bf193d3b5e64a81c3197d3b5622684668177093405d4527898201140c645238a4e11ac2914ed381ea055a05dc50f00de0ac205cc0bb0172055a765c16702f11a5676586949da315440ef4ecf88a615441794eb182da3ac2766c75109bd0bbe22982ee8d37129c2568e988c9b193434d46d98e6e1b62368c7850dc1190632086d09d971e143a8469d8f0a1a723a9c6d30dc51c3607781568c8b191438646438c861d4a369c6430da53b2637287770e153b1e29286e10f0a1d7234bc7870d2d3a5e25384ab1d2d1ba62528ddc8c9319243744ec58d2e1e1c34f4ebf9d7e3452761c7850d293b060b3817e9d7f129c6a646678e7e14de3b686668a6714dc23b85329d7b03b407580209d7715c425185729d7301240c64eb78d861e5c3c445b3817a081a2d6c5b308f216b2698c1c1037e06cc6984eb59bf2070c68c4eb39c06070c6904eb1817a161c103417382be05ca17dceb105f63acc5ad831d12ad3ace18b830117213ac67588bab12d20c645ae4eb19d5e2e0418989609d5f0c2c18782f712dd0bee186831105f62d92756c041008a055a755c03101c5324e7558c93004a00a46824c939d56328c0168c929d57009c015802f1929) (ReplayFast.packedGroup 6 0x9c2835c33907e641aa839c61520d141c62338532a0df171c1e0506d8bca0fa2835c3e907960afc5ca50698a0a14d2833c5050a61419628182b0a0c7143c159506180b20b04040505f844e0822111c05909ee088a12dc4b5050600ec12d505d89f206f47a042238582088a82dc0ef0749416623b847505b209c400882b09d8f016427b82c11d8e088a82bc02d0052326282ac3d71ea9414e05b857d068941461e58344a09f0a442734ec39d860612826c00b002e0222825c00b002e021a798c4a31e6141260e481f6a08f07140b9476d89f21db2822c3cb05491d66028875909b9410e25a84dc9e6315ac2734f0f89fa3c3c798504188fe14d281fc47f0a5940f62818f0ca07712a430785a8a073121c2d550378b0a02fc1bc8f4ea06b00ec029503380ae0202329c03b0ca540c601d84f0a05f157426e502d89f21a1a7decfbd0d7d194e3298052a057194c0b944f18ca2014a17ec4f11d5e2d9417e895e9e17140c785502985b202ea813c4b504ad40961eb8f0aa047016404150218a0614b280fc55d0a4140762c2901b894a16ba80cc1331d55405e03181aaa02b0a0c25a803b04b9404e1948ed4a02308fc2ed8748a01f05ac0b481da8b17163c2c5500d8b7207ec10d500b80f20564090500982960fc27e0c0971f81401e1998298a00b18b42b74fe387f2176431b815b1fc63ee27f6c15d012a3fb42304fe5822617c41f640fd8c6e3f9203ac07501fa0482801c0ff0bb60892800c3311da93ffe0ae831908c13d362dd80e9043d3c9e11a8fb08d8b1b143a74ef99e4e180a311c73d0e7e1df43b585d10c46158a3a2c6c10e893ad60e181c11a3935ae6ff81bf1ad5359675a81c1037e359275dc5d91e9939c62db85cc93f33cec39b8e708187031c061815693df103c20883f713f126262078411081227ba4b9c0071df117be2f7898905f225ca2f7c31305fa2f122f5c5eb0bde3aec2494ffd8aa202841784fd781d23f5a4acc0630a0a06ba278c2f906260c2c4ac44ef89de11d4278414981d216ec0a486bf04393fee06d80e100413fe61a483a69fef12a42d54fd98aa23f627fac50d03613fbe7f78ff39fe6244c0f8892e8623056c1888fb89fe73f9c7f74ff18bb217fa364c6c9023d3fbe4c68b1903de29ea7f6c2d50deb1bd439f4feb83f63c227f0c0e91fc13fa605e82029fcf07d40f98a149fcb11747f1cf270bf93f86224823f0b7607ec10e8fdf8d8218927a6c6371e993f767bb81de9fb7093c12683ea9fb302840ef4fd78b76087237cc64b0df13f561f78fd3829a0bba7e8c67f02411b2633e86c89f9f03bc3cf4f8b829a0fba07dc0a11f15033e06780fa8dbf1b7c08085d902920e3c1e94fcd84c20a4a7e5c4a709d93f2607783a89f8f1ca43784fc58b7a18c27e1c29d1f8314fc16a458b8b1618c27dfc6430d153ef63a084609f7716042d74fb9882618dc1514fb78a0a06b2695c1bf1a551c36228870c9f6b037406c80209f670d2479a4fb183b2077c2a581b087ab177c14e83d49f5f025c16b4fad8be20fc207dc0fb023d3eae1f883ef069211027cec5150c6a106c08085d9053a17fc7ce83d48f271c9c33a46838bc21a0a33fc67f0f253ea60e28d2a9f4f054407b4f4d9e9a0a8a7d2c43308c93e8e255817a9f4304341f74f9f8a760b527cec6df0f213e6e08985f107dd3e662198f569f2f03bc7cac0cd01ed3e4e07f81209f2304842f182a2851b094c14646638dde198a7c7c54703b93e2e2a881dc9f131bbc16b4f6f8a6e19ea7b0c0df01ed3d362ff8f278ede1cea787c6a30d093bbe323864e9dd712fc76fc4a309d13a4e0a4874c9b2715142b6479f84c20ea23cec5d90e551e6e2a285728f33151c0ed47978d961d123cac0c90b2208223c6c18d01ee1e2e003801301c51a0622286808f0f05a47c5478582d23e223bfc2831e9904760ad811c8b930eec2e447779b263d823b9c63b1e4d0dbe24e836e8edb12747774463889a118a3a1c4471edd1cde1608e928e57111c78746cf805e3b7a22fc49b1dd5069e0b181a6834b058c0d242a7848e0a9a151c44508bd095e122825684bb091412e421f8482087a0c2c1610309088e12382a28437090410d4201847e088a0e7c243039d05d60af817482ef057c0bb416582ca08021a1c24906850966122825884b7091412d425f848a097a19fc249067d0d1e1248346868309241a043d1888e0f421eac44707a90b5622582d48c971b3c32546cb8d9e1b2a360c6cf0d8105263a181488e271d0c389467d8e8619f2376c7430dd91bde3a186f68dbf1d0c39546698e8619a2366c7430dbd001636680048d571b3435546938d9a1a4a330c6cd0cc1196636686588c8f1cdc32347358e6e1cd2391c7370e451c0e39b87028cbf1cdc32f470f8e6e1c3a01fc76d007d1dae3b6876a8deb1db437a46b38efe1aca38bc77f0e2d1dbe3c6878a8e531e3439446c58f1a1b12358c78d0d611d263cb87488e4f1e5c39347158f2e1c52377c7970ddd1b0e3cb86c28d6f1e5c35b47698ed21dca399c7690e651c863b487208e631ddc39846ff8eee1bfa372c7770dc91aa63bb86a88cbb1ddc32e471d8f0e1c7237ec7870df91a9e3c386a68d0f1e14343463f8f0a18fa383c7850e0d18963cf86248e9f1e64312474d8f3a18923a5c79b0c491d263ca86248aff1dbc2bf44738e9611ca3a3c74908e5)) (q (ReplayFast.packedGroup 6 0x338413d8ce6851333746d082891cc136867328e7a9b3b12dc0c24d899b12082c1088e4e9b1336741068d889b1b368472d82111b193686106820b1b4139a6734820d1c6d3996144827d1cc932367a88ead0319321e2c58208990b0fec22e4b85876a2e12640c1fb042d31fe2a48492989b18a41774c33812a0c2429d82d6985301b41ef82b29843018c0d84c058c52185a5fdc0ff0c76056c1fd845d0e7a1ce439d877d0d8617842e98f09041e047a5f9c36106da31f47a98c6897bf04040904bdb82b6047a090c15b02412e1631d8e7096ff08441078c3296ef1144227841107f62e724edc44d08a2113c4ed89f107ee27ca531c0b320a1298653083b514c51dfe228844f0b0a0d621cbc1531f2a31b41c88bfb0c5e114422784cd01060cb484483cf181630dc1cb8c7918d20e2c3bf837b18e2426c63083cb0ade15745ef477f893631b41c88bfb04a2113422884cd17f20a5c0cf802916ea2dac1dd877e96e7094414b4b67844e077228ec45108a614721c8c45108a60e425b0c1311df529a60cf817493ab077c4ac4681890e11e429a43cf865a0f3c61b45c380c606ba1e7d089079e424c63843cfa112020c2278c0b1e16170c1e78c608b870e5c634443982623aaa1e7c3cb079e31d42268451089e114c14b8f79033a29a45388c6d076a126c1c98bf9188e06740148f40879f1134228844f16f62dcc63683b516fd0e5e1bc9082865b307c167cbdb1eb20f3c5ed8133089a113c21c83cf0c9231a41e78bdb059e31741cb845108a60cb21cbc13300660a5c78b808d08ea0044790432d84de11d478b42cf879e0dec5ed813307e631d43178251052e2fec5b083970716323c646832d0ada3214167855b0b862e12196c62f089a114c2b7832c859f32345f98c750c5e113422784530ada32142ad89d516ce2e045be8101059e1a025b0c0830c5e1134228844f08a62de44e78b6116e62dd431d8101023a0bd42b68b7697f709fc6364bdb8106302a450cc05212230423b2c163092e40b23a3c20704650f3e7c683ce88b332041e58c86879f1d940418c750c561144227845318020f3c6158c29092e2f6c61686170bf23c54611824709ee0af445088a317520f2c6128f1b183615ec3a3876108b12f6e041908d18011d96041907f1eb23002292c3751ea5136e2ce8bda85a707140dc8c4c8107020c83e80830c5e15bc226844f08a60abc156801108fe3c84199862f0ade1134229829305f63192041c2d32112020c26d8c7918ea057c24d802d037e2fc463082c109ee0164324852506f6308226dd07918ea126c1bd87650aa606745f8868b0c8631b41c98c7d0b8e136a5f8c02d093606fc7714765805a126c2268453072631f463681bf033a171c0b9868b0c86137c13b8285065a3192041c083004a2fe2041c0830eca31e2470c61508791d96844907f186d020e84482d318ea18bc289856f11c2020c32fc37b18f9020e5f882c109ee016424b844d089e070c80f87650cbe020a5f8c64908a2113c63f855d17f6029c5f840838106045c21c4c39826a10e2470cc390386238261cc4f718c1238663082d3211218bc289856f18ea192412382c1092e31a41c98c6d0af2171c80f855d0eba23843434c21848e1a246348c7d072615e43434525889a113c348868d0cbe1d840418525022e17d421d4c19896e00e40cc818497e325dc4c2833b13012da624d8ef093d704d4226844f06f6423a37cc505036119261bb90828a3b30bc7bc8c3888b3157428e44578c2616c21e7c45108a612dc25a8c191ef230821e6c6f905a90e4e2288453096e12d41c8cc471ef23172169cc710c92318463a8c7d18da171c5f8844d08a2110c227845317f2009414589eb188e3de462e829716d22e0c5bf8b7905a60b4422c8457079e0f341c983911d2527ae636828b18fa171c24c84b713d53d0601c8f4a984f1144227908493d700e40cc8f4a8c9319244f58c71184e3182200c44d089e10047a04c27857e3d4c315844d089e31a41e5906b1746102c5d4861118f22ba478181c5186d27ae7a98071029e113c6148c23027230941e5904513d60d746135045984630a47a98c2507960afc315906b089a113c7a0c40d1745192660f8379213a312c8508c79037a13e4829909f04423d043508c6918c231c43249044a0a713e41bc835b18e2318463483cb208a1b9c322905318a54286638835b06f242746258c6109fa31a41e590450dd61b9c351864520a6314c84f82211e8241fc0dc8c36a13f161c05e8208a13b0de42268451089e42746368c6918c231c41e58737173a2e8c1da8ba6a13b12a43089068a137113c2298f14a1331df43a54b77889a11445ba830516ed425e7b385d0a12b11dc0d8504188ea41024e0cb3713820fec59a50938c1e1134227837b086d1db60de876ca123113c229806f0a1e0ad2847c613087542362568f16a11711442279080a113054c07b50878bbe1b147f5502b83ea07cc5064055804a029c0df902b00a9421605f8358980f082c603508388a2113c8414f538b0a3d4a841c0bf06a542061278f1aa0ff12ac0be507d889e114c83dc503055941e6226844f0c2a10da356c4450816165c3b981659ece173206bc0b10af6083c06b86ad02c940be0d0902ea0ef00f40c2504580b20afc8224ca7838a1b3a651cca7041a083c6514ca7994e08446595075897e) (q (ReplayFast.packedGroup 6 0x25cc25381d708ea3ec414b50a18c5242827d8cf8d1f063ec2853c599214d42ae2dc859d214f0594230509ba136251a7d8cecb128e001c2a8827489b7166426d4f1b92e6075c78d8ed5066215444a34d0b829a342c0ec4a2b8226043411e4947945624440f18946945707940f78a2a949329240f789609e37075c4b98f1a8d671acc33c4f1b894e11d476580071f6224444b081e31e36251a7d8c1e503de28ac5248f1b8aa20cd4138828892e725cc0eb4ec58aa218bc13a8f1900223ec26dac5511d8925ce0f881e703e6129c23d84751f1a3b2c00389731f063cfa4b9cecb000e129c23a88fb12061544138833105111ba631985990b991b766fb81971b59084e293815683af084c0eb86dd15562c6450984a5125a07a454a855112e6429c3744973925a25cc7f68cc1015637ca4b9cf1b1a2e029c65b474b800e3cfa36ecb19142611d4314862f125a1b7456e874b197a06540538db11a3a0634646812d12e51d2e23a8197034232bc7be818c8dbb13640268cbc8427075c10986dc8d73089c6104699925607d450842138d32129423c8d3b0c723c8c2af90ab05223d2c2a890b103ea246448d89230b72112c1098195198216742cc90ad1249084e48d89190426054429380f5018217de6da8d71041e369a109c2410a7218b407b83a9019a249c7a686b90d761ac43a58219042617dc0fd901f046e2472858cd3b13fe1ba47a585510b3a166450590ada03e118c19950ab996e37cc8558195215a36aa855c9ff11f2166405390ab203d42b675c8294a107282c6ffc1f512491a667a581c70aa209dc69d90b10d32157465e8db1032a282447c8a010b7218e425782970b2a09442e58c330dee1e0a34cc2771bfe32fc6d990ad2106306401c86990cae014c0138ef51af542c623a86290c5e0424646818d000e00dc0088de7215a157465e8dbf1a3a029c0128ee3009e42be32b86a0a15b37fc65f8d1f210a3ee27a5cf4b03d607d448b46dd89de1b727d8c0471f623b940ec50ab89ea345a762ce4f04de004404e8da11f6208b40ec41859d8a0612854d02b124d1b760eb86dc993b07244fe4ae195c2145456846dd993a157465e84750dba15440c48db1032a3d2a36ec3312152157c36e50a99bfe15846f84dd19bae32d41408dd09bcf04b40464c9d9bfe32fc0d08a05051637e238acdff193a32fa36ec55d1bdd0e6e50281f5123d0a36129828d07361c5436e4d0b845a01ac7d84cab845a06c264ec2831bcd075e0eb8cab095a129c5558b191f1a284c7658179000e002c64e892d03d22a542a88d0b1a0233cc853ce970665327649680a9015634047f68c9c9adb35b40538d009d2f18a474b4cab83ae32aa060c62f040e081411480c102ad42960ad9078a147018c0ec4cab894e12b423c8f8d1d9605e4003800b214634ec6858d0119561664107901f19b240b611b82089a773f9c4974d0b88f211d40c682071a16029c47c8195205a35fc1078e089a1735b4685820f1a75428e4ff909383ea2462652c1410235075e65281d69d2f16742cc8b0121422c6a2eec633163613d611d808a854b13d404a80ad05aa0b5c1608059096a14843ae86d10d0e1774152475589ea02542ae80ab05ae12d41418f410ea21d5434387610baa147a652c55d155612b47c68a131d96065c0d08007001611e423a818d040e3294667820f1985075e0eb8e969fdb18a42cc9093163533367f6878083af075c23a8ccca14310bc30b4ccd94263b2c0cb81a1000e0634666509d815633a284dc551066533d66b180a719e9425e5528b050b322c0a849c617211f04dc045478781860d620ebc4a708ea3b2c00381d70316420c7a541d7895a3e340bc8ecb000e002423b90851a06407c11b81b103ae3e9c7d841d783ae1e1a842c1f509aa24ba681c9ff142a23e42cc8d6f014e340a7a5cf4b13f9420e0d08f36a0f30efc835d09708c1414e0fa88eaa0a316e42e84ac38b722b0a823c30715f141167b38460a05f1454503502d9c3e0654680501f942e07d44984fed8ed6158a7e1cdd3058234527dcc0a711f13d4e5098a550a3629f27a5c1ed11f1042623b847503a6062c00881ae819704240654f0f848e3c3a0a4c449029117ae31485ea80ab066c02a46ad8c661ab27a0c497205d3aee1fc8eba9d6b0c1c7f64d6b9d6a35aa778cf0b1de132160ad8c8497bf0fec5ef4a69893629a2531c02d208d0d961b28a62994f057c65343d5812e3f0a083c10707a91dce22287729dc706f47714bf386b62fca5b4c02916d1100620b84009e43056c7dc46cf82be1b3a167c0cd059d3c6e05480ab1929378e142827b1bc53c2e0f481e50fe93bc63d181e30f4d3b8e02b84f903493abe1eb82b2806b00d4755c13501c502e605c80e29cf712ec25e86308d5b0eec3564e638856398a10ec5b904393996031805f03b91bd615186f505ad398e1a48e62862318f428a8ef90621398e08683ec9cc318b431485931ed1396e241847b09cd09f6672827d1cc52f0e0a581388637396c730830306362f0a730ce5b12de0c044c34e5b86320c5c17f89709c9f130c1384da18c5a114407983a919e3010c0ab49639d5e258c4b383031721258e18c82ff12c533866708319062e0c2c4b44ce199c2261c186896699c30c6c1878baa99bb337464dc0ab0152326a66eccf1014e357a144c28919ba0a0c6d04cdd8512) (ReplayFast.packedGroup 6 0x14e411a823b159a2c6c4a8823f0bb62c6455f86330ce91d161048d150aa22e1c6d681f103ea248c0cd818f033a11e448c87450b2a129469d891b19b218e42dc82370b96407c3c18d890e8224ac1828f208e8b07d40f8819d031e248c48c8dad1a76246c31c85b90e8a24ac6c48cf50b9536263c187790cfa1adc10d821f041604f40a0811f07e63d5a3a2c5b90c7218a40ad83051afe407c11b8617123a0fcc8068745054535fe2cc8f211ece172a67ac5990b3a407c8508924970f08240f88d150aa207d4491844b031e14e411a823b123a407c48c85db0c6a2e1a66cc919123a246c10281fb19b12e1e11f8d3b123619d62dc83119fbe4032104cd150cea082450981c11a62042468581d5094a24442a8847b08ea18bc0ab870d01da427467a8f3f0661082668182090cea34542a88a0912ee36b41888a111afe407c6e085ac8623285418882370b4e280c50580ff01a63dca188c5950622407a1b8c33906e1082633a8d1508f211dc317823512ee2e1c50981c11a6206fc08481d50362342c00b8157041234f410580f51a192e1e2a88b871a0707040df8d4e970f08ec11a86290a722824501901f089608fc2ed86350b5a393c50a4a43881e281a51ec079140d19d64bb8a3d0cea284a51ec1c11a6206fc51e82271ade083469e4675948636b44bb8d150aa211e431488f91bc205645008d03203e08dc30b8a03040a0fcc07f8b87023e19d42f086c30e763fac7928a0f084a28425c3c0cd01a636245c38a0a9a0740bc6814dc19eae281c2118ccf9f3a283a188c4130622281a521c23512ee28f45098d150aa208d44bb8a3d1412112c11d84790a72407c6f98fee947b11e423b81c11a6206fc0d88d6f002e08341048d3c92ef370451e45dd84a20ea2038c1d700e2345472e8a43033a063c2ee8595094a333c4a8817112ee26e458c8abf0b7232942e586330c762c6c5898d7f8c263d5a4bbc47908ea08d409689771afe082c1028e08999f16540cd818f033a01c40f881f51232333c6d68d3b123618e47114ccf894a11d40968ccb12ef18a4317862d05f63dea2eeca430336063c0ce8d1500e2333c4a8817112ee26e458c85dd1fda2afc711c5b9194a172a4bbc12d1fde3fb44bb4ccf9486066c0c7819d03e207d4667808a994b1e0c3bc867d0d6e086c10f820b027a3292667c9191a2a08ec096901f1a7616644bbcd0112ee333a521cd151cba38d47318a3d142607040d98a430115360e0fd8e229487165423b823b046a29f46108a431b06176c105820114f61b0c3198eb78f1217ea731ce350b2a345472e84771b82398c0e081b303e6022c11d8235122a308448086351b06176c10585fb1d6e0802731ce351a2a022c2a88a09089623e46e086290a7208ec11a901f140618d411f85db1fce16b4727ca010b723f843128a0d0d96398c7f58a0e9c6b345472e84771c9e28f471a8a129cbb18bc0988efb01ea026403081569c6b07040d986b99d7e08441058e350d72397275fcda31b06083461082271b1d393e727808a8bc7104c79085e30249393e6e08477046a04c46108e4f038206cc6c182111c69393e11a823b1b8234542a884790a72282480f844b1a7637ce2cc86351406081450085b903f6404472e87791bc715742e54951955607bc4a84de191f20c245044dc193fe07cc47e4db9940a07cc4814dad9b5a07c48294dad91d207cc4c94d1583ce3d2c509892d03d22a52688c90d009215447274caf8d6e3d325c3d0a106652d7e6888dc096bb083c6b94a5d9bda378c6fb4a5588463d5a4a3c9471bb5042e085810f0479251e0e18d1483cf251c0f981e703e223ea4b9cdf10386345a4b8c5170a322d7a4b4c113046525865c3851b16b92436024818a8d2b32bc0cb8cbc85f701140c641d783ae25cc17d8961121a11dc4a389110d2a261c7ab8969211e327c4b88f1d12ef18a4317862d0a4e3dea4b8cc29025e3f0c47b807d1a3d1a560eb897305f62584486894709de2634488862d12e226041dd897714aa0ed434a4a559a1611ec23a8ec504d21c347c180991ff5260665c81951b5925c6316852702123ae41d48df9076a26024b0c1ef094a1334486847712c23d5c52a908f00f63afa4b0c1ef128e154452e8a75060e0ccc8568df285f7075c4b98f1b05f51a567e4898085f7243448882fb1eae423c6dc42fb921a426c4a3855112e2071c76a898705f609dc7d8869485f7251c2a8896105f6378278dc1d712e607bc48689470aa2297478d83331eae2954847807b1ad6359468f8f530c263acc2e38a7a9e3707bc0f28ed514ea0c1c6f68cb70d2a0a2c6f7490d83e607c448689050a323c8a6fccdf9036e36f26f5d08f1ead24360f881e703e623ec2a8890721463d5c482908f0a323c6c68f80bb00fa37ac474829d084e2432851c1f303e2079c47d8551066607c40f381f311f63b542a8890f120e0c146ea4db99ad6068464f4715a1661c540db8dbf050636e26f3cde702ad3c6e6b5855d1b8337040da8d1e9be732dc6d58df31e36065411b8a7b147a166453e4f1b9be23c6c0e18c211a2d306604c90a28d2b11dc24a8cb71bde42b46d581a1096e306434a84dca16732fc858c1b7196134460e181b71a2133066518cc0a15b37c478d81c303a6170c68b4de188ea32dc6f78f1b050604246da8de09f630be44b44f1b9be206dc6dd49739e36)))) (q (q (ReplayFast.packedGroup 6 0x8ec11b85a7040a185c1f98429055a1bd422d8a97142a254c5778ac115f62b3c588818303f60a74703445b88aa2b8c31d845b153e27fc54d89a709b23c6a22dc63b08aa2b8c222873f0cc60efc22d873d0e721df437787270e9613648288ab515622adc0838aba8e97282450383d5141d198e5598ac50cc62b6239fc9fd150e26945428a91077e13645fd46f588f611d427284af1d963e343a542a580e2151422a86f515c611142a38475031211dc29c8e8b1d2e3494197863b0b321cfc52182a51ac208d40d687551c321294762473f8c7627f45418a87122e16e426c815d20f11bd622280710a8a151c29c84e51b8215d417a8e8b1d2e349431d86f514860a946b082350eaa07a448d873f12391d565008a030e7f16e42ed90110f123d12152c0710a8e3a5c74585990c761dcc2a28553092a14e43168f2102b63f8c53e87390e761cfc7f086ef0ede14dc1da8f450c3e35fc15281e912523ecc49342a58fe61fdc50488f90eaa0a92521c455081e290c6f0c1e912411bd631d8a891516245c207815d012a2dcc37a477380e215142a38de11cfe1dcc11d82371ee5401e2e985cd0b722acc26c8a009fe318ec8524ac38e7a1df42ce85cd1fc22b0a7f6cfe108b51dce7458e971a4a3f7c3b9863b0776167420584e51fc215d417a845a9ee73a2c74b8fdf1ac2034c7b980ff123a3f9e0f48a029ac335844c947739d163a5c31d8d251e463f7c1dd840b1fc21dcc22d815d12460bfc48f4fe18e7a1cec3be876f0b9a187c7a24fdf924a07a45054d259a4a285a73fc4450a722a3454b8a8315020eec2ce863b048216e42e687830ef21d043a48f65134a08d411d8a850bb62a626f0c45500e21514251852b0ace37045718ec5142e28547918e7e9b8301c42b38dc097630ce41f84b89875237841d14b7180ce06ba597cb8916e216745974b399762167459c4fb19bf2170c6b24f7b95ee2bac5658b0d1ee3041c7a9cfc707a938c61f8814b075537e67188df8964b19fc08f4b1f963e2c947a5c5a112a5368e2d08da29e4b16642cb8a34963f16642cb8b1e9c6306cc0e08e30946316645184ec59d8a15d267bccb9033a33da665c19d031e332a521ca4314212b8e7928ae315ee0bdc5754ae386162b8a792cadb15a60be4568416582ca116a6f7ca09140e0bdc5024dab9b5637ba791c5990b2e2a9278dc15b0b7241e2571c2ff15c5385e0cd8df69bdf37bc0c78e169b6306746fd4dab833a065c6d54d31834206540cd8db099a306cc6684b5f9a622d7a73fc4a90ace39fa77cc5a72141360e2168fa09a7b24f417c89448f1f068c6c14665888e3732331c5b91b99049620d851b024a180c33280ac8baf34f40db8d28824b18cc2cc841b0a36180c3c7877d0b9a0a2c2e5407582ba025403d84110dea0a8c39d873f0bc214dc03a812501590b5e31d851b0b32103c30140d18c761182067c0791359012e03c8159012618cc2cc804b0b9a172c13f828b05ae198c056404b883601e40ac844b0126090c3c187790cfa19a437b8749019e01d409180ad05ae17542eb80d10096095477740c1840e030400b80130145049601d8125019e034431f9030980b0fcc20b8c050b4e2bfa481c93903c6240a762c4a30956159c65b4ec3921e079451449339d8607bc0f189329d8723f40f28a189d7f28bc0f289149c5f07a41838a8a9c3338bc0e48e189d4b24ac0f48a929d2f24644ff81e915013a2e50a892f03d22a5a6b0c8eb03d22692692c93103d22a6253ec63b0b32398a3a5cf830e9501c60388e351a4a01c468a8d610aa2128c23a8a7d1a220cd41448a489ac338d42a8853316263634496823b0c2a26e4576808b0666104403c8d609cc7104c77c8f209a4b398c68a855100e2128c23a8a7d066a0e6c68a8d11051129f668a85511a4a01c24cfd09312ed23de47b899e931f29f40f7898e9cc738d40384dcd8482421a6dccf710545330618e8cc09b6b370c0da8d209b1b411c49648f7937207bc47b4987930e07bc5894cc1860a248a656c90703e6282253dcd8d195a37347004149829233024c6ca7b03de2632688cd111b6925464a8897687370e6c0f88db89b9b083c1088dcc9c9f2aa42cc8b169c6b14cc711c6151ead37ce2ec90988d8b1b141004de3837e357a6f0c0f106ad37661df8ea49b83128c14c4cf39bb2066c6734cb799e606840ce8cb69af3001c1384d3f82b63e4a679cdef033633ca692c4a3200d33d631e846099b718f422d4cad9b1a35e2652ce8b19c9328e685815680e311f40384b878972097a3a2cec30d111afe3178007002201040228de68d4f05741df84610ccf199c0564675897241da2eec6b7043d0fbe353868b02e508260808fd11fe1075e73382811d1905260b78ca3195a082c66d413b94560fba091c12302760492084c5990c6a19e433e877d0f223d14301861f1bc5039620d8a0680e3075c0388209031e03940e08d31037e042469240e58e8a24b468a855115f208240c7819d08f219d44dc895102922c4c58c8abf0d7e16e407285cb0c663d5c58d8613046e2b341028aed03f601e469f40e5812a14e431687830ef2329437b86b70152087c7a682d701ca177458446bf8b2a3a5a0a4c159012a14e4316830716322afc31d82410b7235fc58d8237159a03fc0fd900d02921afc58486f701de177416b46759a2a154457c844b031e) (q (ReplayFast.packedGroup 6 0x3a4749429b8a8e03c41528f571daa0bd471a804b02f608642a784e90a7218b40b2829b05962aac2ce85d505aa0ec45848fc91d7234c467542d59b623aa2165c21903ea421431c899f123624842ce85b90b961e043b585630a2a407c11d86131b5a38040c78d8885373d5c84782f50a96151c2a8862d142632b447c89771402281c2ce829b076240ac79a85851ada157474d429b8b72025431c86290a7218b42e687830e321bdc61982d504a20a6c14e8fc9141e28342128a2b01d22ec41cc40f1809605ec2a382190a9e13a42a585510c5a0b2c31d85c902ca0d2c07884cf125a2afc584815d076a118439e86bb0efa3d340cb9050899f18ec0fa90852152246c1da85d11bee1de40c78cae81e315442a382cb0a96284c65688f9141a0ed4078434b86963cd2078ca010b7209040ae87f70fe6151c509863b088a15dc0e385391d6a118439e87390d761df4377874920a2173461984fb09a2133c2ca868501e2193450686751e99172610c863b077617244968aab0cee2afa2e4c2190d320eec31d81f5210a267c48d90510b3a16e43c185c90e8236b466d823b0816407a34cc3bb0c7623e44bb8a010cef0574855466383ea407c6d6892312423e74494461b942632b45038a17199e264a2e9c5d30c36173a2eac6130b5903c6314862d06960dcc1d385931d72054407881d9044e080a2a5c5470a96153c02585d50bae07d441b88391e85175e3d487a7092517563fa87f91e8517460fa9085124e16dc2e8437386960e8a165ccc11b190a9634c8b12843334ec58c4165a1062c02092c62d04de09c479a8f83002636841bb812b01c503060538d6680eb166431d8fec80e318ec2ce840902c9012e0388547009624cc16b807508f2030411b820500e2151c23b81ad0a56012c10c81ef03c608ec092421988f208dc1028477035a08ec29581a31452287450d899508c62894510859d01a601f420b8c810d66048a03ac0710a8e012c16b804b00e2151c499804b00ea11e40608237040a01c42a38477035a14ac0d1c1e303ca23fc48081a303f61e3c0e081c31b6e05e46944075809601c42a38933009614e403885470a8a030411d807503de11e40608237040a01c42a38477035a08ec295804b024b24d449b81fb11da24ec045807d0bad01d65118a19143626542dc88fb02b618ec04a830700ee01d450f83bf1ffe41e4353873905063e2203ac3070ff61ffc13b80751441030602580710a8e0b5c02580710a8e24cc0388547054a012c09281ef03c60b2c2a2847908ee05c431485390182251449c894b126a24f426c86330b3209042dc844b0b961de43bd90110e921ac449b85d9043208d44a188ed1456034c119893f035e01bc211813a8597119c4a24125809601c42a3893300e2151c02582a50a8a14e409282cb046a3afc0f286330486241c47f8901089616e40d185db03f61b1217bc1e512050b2e038804b0a8e3afc0258071054a04940f2854706e615142cc89030c66079448388e9120a146c17b841b00fa180c3c886ed059504962a383730a8a14e45118a1b145e112c2dc86330b3204944ca8235143a28842ed90110a363ada092ca1b0b72287c51188fb145e1664319809502b201dc181812514410dce2338ec2854b012c0388547054a0b5e16b81ef03c6252216bca2d03ca244a152c0710096151c152893303c607bc31d8455088a15142a38539129624ec69e89350a360b5c2dc8a7d0f1223b48088235126d0a96038804b0a8e24cc2a38ebf0c7611142a28539054a0794482890711fe146c16b82f90b721e2453e901111d208d448042a58c7611142a285470a72288c5108a1b145e0be416b85b90a361e2453e9011132a08d450e428f8b3a1664533404b80e2151c74580710a8e1514152804b0a5608ec11b866306e60a3c74b43738c523be42d38a93136e2bac5718617180a10a47bd428f80e20a94025823b046e151c331825508f2081423a8189051e073c0f4891f09b23f7c2ce86cd094a12b46988cd8839f2a245468a83150e26940e78a84851f2a4c56d8abd15962bfc26c818303f6167470684a51c11095650889ff140228144c98a0308c6282c50381cf8b3a0ef4069841719020dcc38986b4809701c42a38e8b039e012c4ff41cf8a7201c42a38545054a11d40c48663051e1a6c23b849503d2073c7ab8ed5084615a448f89211236248c49482ad09b2060c14e8e14839f090c58b8adb15ee20bc55e8e4f15c618cc26c844b012e16e40c185cb0f061de437b867720221d247e08faf039e175412a8f0e809714e403885470a8a0a94331828f0d36125450b87f30fee28245088a07140228146f785b91e0a358402588f88d3727f45498a8b15062a0454c8a87089609042dc86330b3213647ab85cb08461bd2147c0710a8e0a9433185450b5a0a3c34d8a9f15522abc4ff8f230d991a6e03885470a8a11d40c482a50cc60a3c2d687270d3610540f4891f0d9b07a4038854708ea062426c891b0306387c2b48ed4882b14e450b8a09140e282c5028633089610541de8755200e08d43c189930e26034c1b9469b94222af40c18e10851f11d40c489fd15122a2c5468a8315322c7c54384d9077a18cc17b869b20a21e0c3668f1d051d1c9e2ce90968deb37cc548466388ce116e7528a10854b01c42a384750312151423c84770c5214e43b982a50a56) (ReplayFast.packedGroup 6 0x12ee46683b31105116e46383b710fd0e6e0ad85e28637106c2038ba285ff145474d42558a0e0ac20eac06100be055a0e9c5d7128903ae075854f03a639740ea8c1901ee0544793808a83ab1afc0c641d381d6151c02585d501d603c42a38255009612ec17f817b0a9e327c5af8d6b03a6068407780ed06223cfa0e9c62f03a6075465142ff809603c42a3817b0a9e15443168d11024a40047e4831b066a32dc17f83b71bc6297217fca6d03e6242a144cc9f1ad60a2c6b2412587362922075c0f1009618a4317862d03ce150c2a08189126605ec07581250b860bfc77086b101e2079c314862f0c5a012c075812505120bfc77084670a8205ec2a182d71d861acc1da85cf01de1a9c7c1854b06963d8424980191df507962c981e512110bfe2a0857505ef13d429a4289824a03ac07881e70a861514025862f05ee13b436e8288824b012c0bd80f103ce1504314862f0c5a0494077845b16be3b8417f445b8c5e158c5b88ee4824b03c40f3812508ce012c0bd89330a86062416b845b03c607bc0b8894512820ed44c0445b81e2079c0928467009605ec2a082d70c5218bc31685cf05fe3b843648fb085ff049407582988453001c00480a2824b012c0bd80f11266079c2a1818905ae0bdc27681251a6213640b88cbc824b012c07881e70a8a15040758229024a0bdc0bd89631a8a06fc6ea42299daa0b5c17b85cf076e05ec2e88c9b121e0bfc48340c5818a08a410141a3808609c2075c04b02f603c449981e70a8606242a082d70ace15a435c86cd0b861a64233808b047608d4098845b1ec23ec47c180eb0b9e080c1da81a31451116e2d6845a8d3303c40f385410b86012c0bd85430a8a18bc17b86990dbb09bc13880ef000e00440218de68d9b03c40f38569009605ec2a181890ace1ae42a08c9f16be35ac2b181af045a019c3868fb105160bdc23385cf0d930ed476145cf9216079451342f785ee173a35ccd311e6e070434a46b599a232fa359c0f11f6214246fc46b182e242cc0dbc1951b6606dc6d246a79e6a3e0c21cc0bf0871116e147845b036e07046e1469b83f63f5a34cc71503660704713467f94ee0ecc537467780d6055a038c3bb00e1175e1da89408ba337b40df81b31abe170c71545cf927207bc50f45c98bb2101c080867e8b2724fc0f78a248ac714240d6445b9c0606cc0df86b91add105607f859d01a63204359811a86e307040df8d0c823b104408e43118f4a07cc40942cb92ee07c44a842a59b5a23da12acff31319087e4c781f103e624520e7c1831e9903c612a81cf01e2012c29c817b043e11542318f571daa108c17a85c90a8a119c09285690d361b342eb86a71a4a18cc15283b7123e07a450242a585960a94379874a843f0c4410f81cf01e218b422d85d7076a0d2c366421f81e20c44025817b039e18b422d85d70d4e18ec1a586cd01d20a9439e85450c76105407886a70b72150c0c483710432133482887790d6e087c0c1818f122e38bc6f64415941219dc47c437185ea15a423082cb02ba23e2188c04b02f6073c2e880f10c5a2a5458984bb14262afc0c18311077e0ed456e8b0901de3d7479a8f831ec23fe40c4837713722c3c69883fb19910c462e88a13009612ec0bd82cb8596068467b41cf839e09560788e8a839f0c442e481cf08ce03c434c83bd07622b5c092c4670a8615143168fc91eae35e409242178c1e14d20e7c0f1062217242338543009613b40c4817b0d32151474b859d039e08ec10c8414839f03c42e483110d4e16e423386991d2e16742eb84551ac2085c2e785631a4a08dc12a81cf03d2136448f421781e23a5c06986a70c5218b43c1877b0e261ac464082170dba07e411b85ad1a4a164c20c83708d4f2a0c50081e9123519de0ae830708c10c4607883111d1517360cd8cc6862317342a280f10a721a9c35a823b046a19dc1dd8a9315ee284455e8aa9162e2b2c121844b0b72060c31983108cef1ad42e680f10a8208d40d6823b0b5a19dc2a18189009605ec36446b58d4e03c422d8d611d2e18ec73f83bb081a3dcc7b2823715850c462ed83108d4f03c434c45cd8ba203c454a8b1916262c041dd863b14262afc55581830b7216742e687830ef21d0435b8f65201a26e411a8acc8cc7378454441078896041c2ef86628baf012c2a085430bae03c435a86a68dbb24747f38a848d9b249c50681e9151d19fe08f867f1e891a9e2a1854101e2012c2eb86a71ed11b267198dfb1c3a063c64e46c5846e2aba35ac81b03d21fe2353cf0b10311a667ef8a8c88bb18cc22e46858c72166428a8ccd0b9511760ad845c8cef3c8c3938aae8ceb13fc29745d39ece174a22ec4130b323f8422e46638e521d3a25dc4bb09d1193680180ff0d91186e0148eff16d1175627f85308ba3154c2e4c0f11a290dce13083728b77153463f45638c66165c2e6408d801e006c04642a58efa0a942ca8e708a97093c12583a289f720ec41e849289a320c441a8492854b16ec07486290c5a1c5c35d82a4899f083c6e5439987322c541d98b0a87330efc1db8b0685ab134c26c8a128597385c67b42198dba067410c42a587323f5c19c829b83f2164a10cc18f1c3503c62a385510a7218b42a5821901e20a947ab829b08c63c141a584230c36198c4968af9157e2c6c4dc8b09161e112c04a82410b7218cc2ec81590202))) (q (ReplayFast.packedGroup 6 0x31ec50e849518e6128c63b84a7186a31bc16185f9089611142af81c10a460c7a24acc6b18de31ec37f82c318ee12ac61a8a1d092a112422285c706d20f0439087570ac228c237fcc6f143a112c224844518d6171c1b483c10e3e1bfc4104a31833a1382150c44b088e0a82517c3771ea928b61bb90549437111c2228a1a9453111c2248579067d289e6398a25850a31aa011c023006230741b38ef6944315e422384491441288e75c8c4494430cfc50fc35f18d52876635828717ed286e2fc841c94330f0c01d871b0c8209624fcc449088a0d841e18949133f1c1c38d499592ee0f1c4c7c7210dad0a7e225844709ee0a7a4bbc44b0892409a150c0590541107e08c841e9293111c22480b30681251615089378da21cba410c561063d1a3601d8258834f0c8c37f868c80b71a7402d81a7020618fa35cc3db06ae0d4c2de8fc885fb1ae417e8b5b060e2d523c9c06f20c50dc602483708f1b36d40df81b31a65003600680190111167e756818a89971e4c108820d1b0d033e03d80ce83ef346c1068d3881af035c7c08e2303ed0dc6265827083ef035c7c085470ae641041948fa3065624dc0fb900f089a25cc3c68edb03b6054404e81a320d211ec07b869506e23fec2cf8ca48f1b063417d809d02ae077411686f88cf716fc1d44537845e3fd206bc44d0a8e119c76b8ed50ad63d5c847853716be19ec4a4893703ee403c2cd81b1044208dc116822f042639ec04e81d109da11ec06b878c86e3292c5188a4c81af0d6c7fd8c9310420dc406b81bf1a6920866ba80d71b891e4e6ba820f1b891e366b2898d0b3e3c7464f459f90420a3c1de8a348a6f11347ab84670a6e167c217823b0c1a39ec2cd86c50a4e1e32362c5471db625140ed467b813201ac109459f8a6e3d5c2a38467089a08f409782130132167c0ed859b0361167e0e887928b3711fc23b84ec8a6f151c7ab8ed5211e3b5c80983f30ad60bd449b81f7038e154c11a823712ee3b6c0ed80910176167c29b86c5154224644d38aa31e46108c55385d9053a040433d872a8a6f0fcc2cd859915e226f429b89308b3f0fcc17a895315de2c7449789bb0b3e14da4bbc44d0a4e25dc11681d102ad25de260854712ed25264a082270456076c0ee8e7b129125062c582048f2713044bb467b8f26402a29bc15900f2263c10881230cf614dc4a080ac931f3f0c68f498d965e165c596859916dd21664c688c111ce167442c498d8b2e22fc2cc88508427084c76d497b83b625de4a481dc92e7004404c818d1db5165e2cb8f4a8b1b16342c4863092af16f4318858d075525465cd8b330b322e6249bc547089a24e449b84a52036118c2d54937889a151c49c8f2d1f0107de7ab908f1aa2071c49b8f811f4637742a981f71d311aa604c81dc83ef06fc5f8819d0d1a1aa40fb4945813206c249bc945126e3a6a4a4c09d031925160e385531292127c0e0894492933b5c6ee494599d625060148940928741d425f81a300923b6a4a0c19b07df0fbc0fb493d8982063249dc52701ed24e62c185810c6124de2b58ed4926b12b42d844bb918e231425d490da0c2196c111490786521e6a481c63d02ba0c7423049019a0a083c68948ff96ba36da2a0c26f0a8223ee2638630851f0a3c410c95314ca168453f41e182d2078240fc81f1042008247bc475207d23b648c8aab03ea27fa104c15900ee082246bc6290add023e27184e5011d226e1cb8c748eb3066c3fd455d8076157424b81a1096a0a0c3ac4883816602c471e483b849620ea43fc53f1f5d20f60148a688ff7127c53147738bca360a1a5c5bd06951d06265890c8dbf111c36f43cd88960f3227ac74109e90c5e3fd831717060eb45bc467f8cfe1dca41dc4c3092520de73e882f905e0b1c15c8d4290371544126881b04a90e7e1cf8358862f1fec1dd83168ff72db45b783b516d51fde3fb87fb1ac606e46f848359196235c19d88bc9063141c156482f9a9e0aec739481b80323d0a409c4a30a611ffe2028411179d1d7e1b38d468a471bf43af85228ff71fdc71644c5898a06223fbc7f703763ea23fbcd17037a36ea3fac03d1ddd1a566988ccb0d29014685780508fe732a4675836719c51e9e32c804e8f1f15ec2d147818af2168a3bdc3b7077a22d218bc3b116e90c2e3bd830b062e226a3bdc897061a236a3b9ca4b148e0ed4522467f8cfe0edc1df8a6a8d933a3474d835f1d0916462c886c88ed725cc0e08d63037e25ca3aacb5f01e11d3e1fd8b948e9704041fd8bda8e83092c14b473f84960a5239bc0c9070517fe59285fe8e4f0d3422047198c76429a38bc63b076a41145c246cb8a0e0b6c1564625847e16e40fd86250d821b2c38ac21d02820892389c4290c2d1bce0ae86f281fb165c1dd840b01f91bd679d89f90e6e0b2473946f380f210447c846ef884e3e82376c6730eb5199e33382a28dbb3dbc05646cd8c7616dc1da906a8d9303241ab46bf884a185a35cc2fd12c6255a359c03d170d1ac62cc859d12f50c660ae863b063241e2353c3251da90dce31683730b751a6605f837c8bc7003400c80868baf0ccc14a45d18c5218b471845cf895214b22c9cd7b041e373a2b1c20d1b1d153e0eb8cf88a873a3c1068e3e84fb09f473b4541898609ba25dcffb01ed116e25d845b0a820ed443c44bb8976237a2a0c3bf08b513d679f84c3052d) (q (ReplayFast.packedGroup 6 0x12ec01144e185d20bd413283ab07c61c7a18acb5b12be0c545c043e38c4e0e7427043ab82a2110c17a86310756092c13582e504c2008c22282f50df617a425484a504c615b46708b5a87570eac1f182ea85d309940a8862d05d20ea225dc1a705870b0c637449588860b0c31883dd18dd0b0e1618c76869f12942d442b98a9a09ac178427b98e609ec62d429b888e112462f8c67181202dc1a38ec9054109960118265053618b415c85851e690ae6316854b06b62e2413085450046111c1a785bb0952129463b8a2705722df2186cba3061a3b745f4434f888e111417a8ed511a5069e12684a9034d0996132829b85ea0bc413082850536008a185c24d0b0a0f5c2498465112d0a6e2218939050f0d6c2d742858046111417a84a9094a15b463b8c6b18e60a142ad8ed517010996011844505ea151414382650952129414d83d705c6119413c8293170231dc15cc55b18e5099601182f5050e1614316854b0a92153413284928537008c252829b18be31ac63982850ab6125214dc023095231da131c0230952098c63b42878c5a1c7c1d382e30d15099617a8ed50a8a18b42228fcf0615008e382802284c70ae462f4033890212141358756804731ec224844500660d3c011882104c22f942ce8b44827f1c045f14023869e00cc14380230892111417a84bb1042092c130826504c623145e585e906fa0e0c27083f3085210ac0668be713e604fc1558445089223147fd413f88921114462813f0dfa0bbc5a9862d0b760a6c326482185ea0a5401944bb80660bd414a824f069e00cc14380230892111417a826104ca098c4628bcb069a16ec24982a905de054404d84ba8f3731ac1b4835f18de0f5c633434f8896111463d82870f360d3c5da479b888a112c2248bbb06920df4225844508522f1c2258445167616645e2434f978a167459d4033888a112c0198a1d16c900ce14380230886111417a8033049e0c841a78a1d10fa16ec3ab839d04d617a431847578b760bac17882a902a219ec249427998d609e462d43c7878e31aa019c03306411a2e0a58151189a0fc2019c28705ea1c7c019862d0c520b8c80483a6806703bc17a871f04d6092c1438023088a0e9c31385bd09c20bbc154849310fa00cc17a871f00460e9c14382a904961114345817489c3053417283f0850f112c2238449088a0bd4143870517ba2ef438f84e1061d1c7e1d283a302a218b41784373888e11142248bdd0c5a3cd2143c2f51daa0dca019c033050d1c1617a8ed4861f0c3c5bd4373888a111c1b98b7b0e071114223830e86e7111422388d308962ef42248bdd049e008c17a84e11ffa2d345938703179e0dcc1788151013e19ec0c58a7103063112381cc7b088e11145f5859d168d0c3e4c1830f17450bb617582ed0c5a05441d5470192fe0c545cf46ff85d60bb43148f8a87d70fa41f586291fa51bf60898fac8df721f4345c7c3061e225a2e8c5d105d517a62f485ed0925190e2a282ee864311242228b9f16ea0c3c4bf431f8c5a0b8c1d5430b861621f215dc51518ed05d625e85bd092500ce63d8033089211146358c67050a171c1af82bb078100ce63d81750ab631ac142844b088a00cc18f87010e420c82019c1750ab631ac142849518f6008c16182c718be31bc60483d7204a121c5178c1d00663c5c61a44fd97e230d21e3c36918dd0c8e280850307d10aee4cf8a28834f140c2494175944a31dc0ba81a7181231ec63585c708961124222856101520f1c19141a7899a008c17a81a7057614c429a808b0f36112c22384451e1a1dcc5de405d8896111c02e84fd054d0aee225844709e6140c2828c5f1892017415386e30da61bf44bb8c5b0116138462f8773057513862258447089211145ee826117790aee22584450a66154c18f82b7211e31ba0d3c2f501163e94838417598ee28940ba81a71eb230220d3c023088e11140d384e116f62d6c15d807d058a317c4e98c6f0a0610b429a44e1888e1384280850318be0aec5ac86ef1e7913860d382f50a6a3e9479e82f51f4a111c03e82c513a2109463741a7888e11145688ad915b60aec1628c5f18de140c212853482eb289463d8c3517ee05d441e8211183a3bd40d3417598d61a2c3218c35033e31ec24c85c70ac21382019c49906da00bc10880330e361c94320869312ee05d462d819314450a1e645828717f9157e14f893714351256225844505720a7c18f86fd0dc50f1e3808721078d0c862e38449088a0f1a019c449088a41ba011c47718f61254190855f18ee0b1c15c8c0918be40946338a210e2219cc0198c73094e008c61a4033892a0c842af8c77058e302415c8c5f00ca04dc26684af0066021a2afca1d094631cc2558c35211e069e604844b088a15845f880a9034d0c8624a855f095630d42518c73143a0c848478c088643112c222832117e1157e24a8c7b143a112c2228c770dfe1c0c37d855f063d008e23b8065204a319c09b8023010d1c0e23b86d10e0e0a7c62f90251442319a37fc6ff18110c86348870301520c8237fcc7718f6287423c844b088a02a419087050cc21a4c37f84a7186a07140168ee9194e40cc1068c1d1892314405e905e8dff31dc63d8a1d088a112c05483210df61b4414f8c5f0e021c8424a847918e631ac22484450b8e0f041ad836d06be307482a8c668a473b1c2d08ee8892b) (ReplayFast.packedGroup 6 0x1e43d3430b98a63b4a079ce7b0a8241d40d180f302ad0aae1648e41058238e4702830f07ae38f41638e3b062a0b3416c82dd05520aac71b84b9007a0c2c12f86db0d4613bc7028edb057206bc7104315858e0cbc71d430f859239040398c38861b163482a40b38166390a185c38b1c7d02ce0598f6a85e306347a4804103b902ce0598cd280e7334c1648e4106ee38f41bd8e470af20d6c1638e3b058238e40398e3720520b6425f8e2120ea0dc413780111c0a0e2415783c9067e1c4406ac6a3057101ce0598e3f00e605f46e240b39c7e0b1c71d82c11c72129c82c8dc51c6e01ce140819b005a194c3fd400581660924015803b05020e2c178847108de097436d86730cb2001406a8073009d0bc6059802b00760e2c1a187110ce6196406a8079009d0bb62c283d706ad0ba62528e4685cf1664301427b88ee09ea172c2bd1d190b8e79785aa8587128c2b5852c857307247714293890211e4276427988a23f12133c4790a59098e18986f2835706ac0338676844b25442cb8b38843b122c23e8534843705ac5af882282df05bc2658e470416366210ac4a30a5a080623f847709d10786241847b09d10696242847d09d10616245847d0a5905ce244847b0a59057e23f847709cd051e0b581e0828b3da42b74143814e020209ec3bf0c7613640c1905120f21de409e85dc828327645cd8413172d04460b087f4820b029c2ae410381660d9c2bc834481cf0cbc06b8330807f00fc2358469030a069201fc173007e1a24236869d034900fe3a28172805f07ec2dc85db0c66166408886af0ef21e2464082150dd2172c2fe85fb005e057c1b5849707e6039c3639003044a08040a18141028a040c08284f90376087431286bd0d821554259814709b2067c0c980d50cd619bc33687610e3a148420783c304361a1c31f857f071600fa10dcf571065051e01781730d2219c406a40e78b32176c31981fb02221e242fd85130bfa0fcc2dc87790b96125c26686af19021ba410a802f0d76086c10e8193096e051c07386250a7215541338f5704c5099e1b58413077e035437684dc84c715bc53a41118d6e1b0c38a4033897e09ba011c2f51daa00cc011844b089211145dd826304f20a4c13482670572044407782c3074e160480d42c38892111422580331776008c131829304f2099c15c8269203a04462258447088a2ef445788ad0bd211245dd8349115e22b4077811107da0dec07b411182223fec79942b985260bd414c4293888a00cc225896316c909e6225844500660a1413c8b64850b0bd414a427b890e16c2132c10d0271098e13184770066112c2228f0d18122e4401184a90509098e019844b088a098c5c8414b9fa217f209fc07d160d00ce01182f50e0a04fc01985850b02052c132868b074d0996011858508860dcc49c414b804600cc2c2813f08860bd449c82e30e3d00ce09f87050046111417a8033094a0a4c0a582631f9a2d6a0a5c2f5004600cc25484a51b260a4c13d814b027e1c1422283d70e3e098418a403385ea04fc13d82b90e0a09942218445006622e41a4871f04c20b9215cc24f049a092c2e840338b7600cc3ab85e909260aa417783e30c6109ee0a5813f0e0a09940118447088a0bd45e7837505ce1c7a0a5c13f0e0a008c2238443088a0bd40a588d305d209ec130826b05c62dec49c81a706190a4e15c802284f704fc01182f504f6161438f427b85ea111c382844502962354469813f04f616ec178815105d2008c33d81a705862e8a13dc023088e111417a84a504f60a4c5bd42e98e0a1114223814b11a6235409f802305ea0c2c17482ed05d616142dd430b888e11141318ba285d311140a58705088e04fc173c261061d052e09f870504ca008c22282f502960fac37f858506920e7413088b916da0b9c1d582ee85cf008c2a4883b05731294513414b827e1c141328023088611140a5814d05ce24e41d586270b7e0fb41a488b909762e5a0a5c2a9027e1c14011844505ea0ae40a586270c52160c17882610df6093401184450926069c25284950615052e3828265088a052c17482c3172d052e2218023027e052c17a82b90e0a099422281a705d222e20a5c58507da052c18f893885d304fc38280230886111417a834907da052c18f893905e2098417484a9094a0b0c185ca2716b50ba609f82f505e2098415c82a9049a1c14222849305cb287443e413f8e0a099401184470886112422282f517ba231c4628bcb09c204fc5f385a50bca169c2dd8fd50552124c17288fb05e10b9622284490e0a231c46282651796008c09f8be70b4e16942238bdd05ea13842f285bb1faa0aa4249844305ca39ec1498320827f1c142248445027e008c2fa854506160bd417485aa89c3008c3828265088a11245e5844717ba10a421589f3173e2f9c1f985950c42051430e85fd0f2219f4805897e8617110c49c426585ea3b541324285858e31da132c26506b616b4011426584ca111422480230c2618441618b9e84cb0a14132815106b6008c223844505ea1c141858b7b04c215347dd879e86170a14382870285d312a4252856c850b0bd476a82650886008c1748939088a0bd41d583e305d6093418586fb050a1d5a185c26505d20eac27082f507c60bac1eb82a90b7e110c0118939088a152c185854d894a0a4a2a5c35b004612ec23e85ae8977))))) (q (q (q (ReplayFast.packedGroup 6 0x4861d587c906e6006c244800f0f52021409081b107c6185411e43e39f023b5c5af412182421cec1b987a1049e093437e87c102020eac3e4815b08aa0fcc246847b046e1f3421d86370bb23c8417a8efd0a2617fc2d580cd070504861b987a10f52093c12686fd0f82040409043ab8f520f8c3d7863d07e60dcc3d0815b06421ee418282a30e7617841d58d3e87c70dcc3d083210f720c143d4824f049a1bf43e081010c7a0fcc0ad82a30e7604862f083f302420eae03e87b486e71f2c11d823507561f3219ac2350d890c4618887ad06e61f2c2dc833501ae1f1431d83210f72112c246801f0496093411d83dd0f421f041fd902d046e1eac3d781fb1b9a39241688e4c86e71f343e5833501ae1f14246801f08f6003c126824f07561bf411a87c106e61e843d582070b563b040ad85990b9237f41058e5887571eb43d7802f0f550cd619a832104963d5c2eb433586421f2c72d8f570f921ec426987b906021f1419a8dd886230eac00a848909060c4411a83e288d714644514311862211ac0f7883888d707d418844698a2a145c412431186221fe21d5c01b001e021c1d5444383ee35a21e4c1ef06210eae1d5847b09120f2429883eb846e0054244848307c7063436243dd849a093c83643c988f6122429a43ab849a1bd4403839f83de20921b9c373080e104c46a43738fd60fe43f443719ad2029c67e43459f3e3f1c395434380f23e4a19ec01b001e0222187c427061d0c862a8824b049a0284179431f8496093c82d43158a8a0baa187c10d1fb50c3642481ed11790c2e0508ece85db03fc0ad863b076a321439e87390e761df436185e11e12047c1078e7085d33f0c6ed42cd8c1218c2163c2d920c909562c68356846328ac1188f2a827b16e409e41cd9ba600b46a14049899601220e5c4ff0a0218c20cccd9f1aee08346c5416f925a411c58940b59fb2095405a410588ee40e2068c5370c6102d605d81da81670eec1d68a6e815f184c49a40a5888210f41eb83828103012c33a40738a0a01ca03fc059010101ce37c81ad00ce077a037c60f2041016e0ad83fb054501462828c20809f0574068404982de377201bc3d70b2100166698005006e0b1c71d8c53059239041608e39009238f41eb80d501860a5c16c82af055a01b4243839f02ad01260028e43016601247238249067200940028e43006e09dc62782c71c760b2472082c11c7240a416c8e211d72058c0de805709f238140cc8039009e13c434e805b0c7e3b8c44180b5067a07340e58d871e060dec6e28a5b0c3602941e6404f8072066425b8249004a1d942784049849200147218497006e09dc1638e3b058238e42bc80491c6e40a471f8e210b8e3ae470284b703321d947664049800a01cc7214005806e09dc1638e3b059239041608e390522334c71f8e3700760124287806f01761e4c75782cd079238f41c582590dae191402782c71c7600dc6698e3f052238dc1608e3905923904024850f00de3abc71e80051b0e02ec166827700760e2c12c86db0d260c9c72381051e0638141858dc4800b0d84002404980923882027c57906be0cfa024c037058e38ec1488e3719a600ec0128277014e013c01b8277058e38ec66982911c6e00ec0288e050982029c02b81bd02c609140128c53059239041608e390ca2195434e863f0cba0124771905d015e01fc0e38221022e062c022804102ae0f7c08a4051814e00940ca8051057104161748f62819f033c48f40f386ea0bb2059c0731c6d00de0598e05006e0b1c71d82c11c72334c01c807301e638dc8148e2081e7065c15c81c90d3e1a5c6ce40b3806e0b0471c82c71c76058471b8cd300e700940824049858238e4008806f031638840e38ee2806f0b0471c82c71c7600dc70282c91c82390c03980b30982070c024801100de062c07881dc8093012472180371c0a0b0471c84c1031603cc155416185b20dc2024c0371c0a012471b82c11c720b247208e4300e613046c3818905560f5c0b08e3c85571e4c07d82ae81e70b0471c82c91c820b1c71d8e4300e600dc70280b31b0e314c1eb8e3d01e60b6471b81619c7e0d840028cd281e70f7c26080bb04aa07742cf40b39b0e054402082dd01aa41d41eb8e371c7a0cbc21184271c7e0e941c5836113d201e44ba403780e6361c01582c71c760b2472082c11c72058401b806905ba035415880bb07ae11fc71088831c7a068c02b82491c6e00f40594037830203cc01b8e21058238e4287806f1da206ba01bc057058e38ec1608e3901e60b6c16680371c6e00f425c824502c201cc6c3802b18a60b2472082b90d421b64323825f015e220c1c483d70b1a0d62079c0371c6e0b0471c80bb1c42015c01e824502c201cc6c3802b1c860b2472082b90d42191c44183d70b360ab201bc16100e6361c0158e43058e38ec1648e41058238e481482d920ea388401b801100ae0abc1eb88831c7a0924059c6470d420ae2039ce43058e38ec1608e390166381415580f300e638dc16c907500220aba06ac06905ba0aba039c2ab1c0a0b2472082c71c76314c71f82c11c7201cc07986cb061a38f41c587931c42334c1408f0101aa1b6a185c1910ff503ce1638e3b0592390462982c11c720f5c1ee83df084e03cc16e8ed281e7314c71e8e3f01e638dc01e838b061605441d28cd3004a0a0478089cf0db6) (ReplayFast.packedGroup 6 0x784090889507620faa090c4230241024e04a809306290786125824f03da09f4160838f1a8d02161d58097010a10bc353812105fe07843e087b9053a09f217fc3ab049e0bfc455830f114d07862178f99049e01e43f1861303c10bfe1d58471053a22dc30983d0824322341d8889e812f0eac04b8873076e227a04bc3ab012e048213ec24b049a093c17f41ed8496093c742838b1ccd04863d883b70f95025e1d583890496025c186834304fa0ebc76a83d50642048419e839f02e60e2c0f68431106a230428a8e66867b3e64217833c87ab229c21887de873f0cc4190839f086207b63f681ed0fa10e7e0b9824f118210ec45e427d87aa1f5c43a8f99024209f444243438756092c03c8343071f0e2c6a04343849e351a187c33b1a8d0c36211830f067a0d0c1d788a706420484186434380f20e3a04bc3ab07e6093412780970dfa108c187833d00f20d0c1c7c39f10ed0d0e03c8159012a1124125824f075e094c4358d57181a03fc1a1838f0d050cf63eb83af0fc5025e1d5800f091a11ec127833d08ae0a7404b8491092a21dc3eb8f99026a16c43bb4495849609341d782530fc604d46cd820b10a11246125824d06b60f541298e5e88af1fa42188456867b092c03c8471053a21ec1298d408487090c19e4471849609341278d53071635621e6c101053a303c1e643eb913e239c126817311c620dc28a832507d60a7445943ab863e0eaa1eac87708621f5a1d5c471118e0eac45a83d510f20ef446641e183c21dda1cfc24f07a2351c1cf83611a0d0f5623388cb07aa1efa238c3ab08d322d41f1c3bb11990eae246847b08d2233423883ab0fce04d41f143ab918e233c319824d049e0eac37e886f112203fc13187be88e3233c31983f30862108c3f388911186176408087bf02b201e40a5859910a511a61f9824d049e184c30a8435085e10a41c187e7118e230c44880cd02b604044178db90c76233213ec173049e0ebc13e888088af22dc1d7887a84fb145413e86c88877145474243eb849609341278ea307163a7a1f1c5ab1ebd0f560f6807510950f461278d4706be354217fce6d0716397a04bc24b049a093c6ef838b1bd1007e14e824307aa14fc04b86f1079a1ca41c783d0802b0a743ce400f863e003c00a88bf001e005445a843b03c209343bd83b510ee22ec00f88590c2a3e6404286a70fc622dc44687bd114e0ba403c829d0422342200fc47b091a16bc00f820708d10056246847b07c6115c21d837b026a00543f383b5076e1fac3eb842f08ce1f6c3f881730fda166417f4015891a007c10383eb002911ae0cd9034802b0054241807503162184425880b03062244415807d1a45115e22b846a88db066c0c78cc288af123400a848300ea20540c685b310ca233442784570306066c661446b891a11ec1f1c3e31ebd11a6125824f1ca20e2c72544578496093c6e4838b1b8d10ee21d831f10a510ee246801f040e0fae125824f1c7a0e2c71b43e38c2616aa007c35b003e003c12783e31d561dda1f1c35b091a11ec22b43d3836606fc69643c9829e18c21cfc37b03c10d1e2248447068d0e5609181590db90e3606f837e85cb3a3473782c11a9109f6246847b1e0a16c20f0c01f001e3aaa00dcce508f6003c00d819b1d82375a00dc807049a39bc125801b04fa32940f0856b0a9e0b046a482e51d1204dc04641e18496006c65281e11cb5006e00d801f002a003c0f0881f0f62022403d8d4883c3078423d800f00ea365476083739302063c2e6433d80ea211a19ac53d0a760c5642383211111078612582970e7e133417a81e10656203c3d288150c76013c39e877d20a22002188c3f71ee10bae125824d062908e63a6838d072a1b841e94121849609342a2832905d5021621283dc80eb0c440428075066a048411c885703e6207211cc33d0ff211ec0078ec1073e0c8400d8489079208e40d883330a6202241b943c9873e0484190847b091214bc00d800f049a0ccc044883703e622721cfc121091a11ec00d800f086210cc2d8817301120e7c1e488c1111a22f428b807b1a9d0f261cf81730792239444e85a10a363a6a1e4c3c908d211aa1e4c24f0d910e7e0b9824f107e20e441484690d910cf6090833d02e207d441c433d867a11ec0078ec102421224126853105d20e7a19ac075002a120c0c687cf08f6003c76081e10d2901d600a84890906063419a80150906063476d80d702420c843ef87d30fd60c1c06b87eb02a20fcc3f783c900ea0fac3f843c98496093c1da83a50fcd0dce12688370fee2264352889c810b0c441b981210792045c00d800f010a0fcc1f1807910490f8e3fc8f750642209c04a883f02b2123423d8489090607d441c80d709a20c1c31b8667032a066c2488d0e8793048419083c901ae0f8c0f7880e87c70fcc1f181ef10110f8e03b8159060e07bc126824f102e3c8439d85e11f262f7c40186fd10190f261e481208757045c21e4373822e0c4400d800f010a0dcc7ba801b091208dc0d8861516bd0dce09083eb107207d43fc412182421f1406b83210f7211ec00d8489001e1ea41b987a1086608d409b853507550dce3d4847b003612240078117010a0dcc3e682370c2a0eae0d88ec116bd0dce00781170f521f24246801f08f612242fa851706e614bc3de87ab01c616c40698da286e7108c3da8f9d0f81)) (q (ReplayFast.packedGroup 6 0x27620c5c48708f214c2044c031089a113c2298b8f17220fec4eb40318112318415b8031089a114c1998c64811341f419d40318112114c2278031055a3182044c089056e058e2268453065e3192044c089057a31e2044c2bf1816062c2b58f590c5e05540b183910302275413b81530d2a02247ca83ce811331d41c982770aa6022426e875b0d26312c5fc8c370052117a0b1c18b0ad62dca018c03102c6062e15b8c6482c70cf42818c6080630cf42818c61057e00c460540898932126c6214031867a15ac63a81550a0a3e3c23f84870916093c27985531896058c04480312111058e0b1824707261134228845304de31745fc82830342062c0e4839718fa126482187510d0e15e42bd8c692116314a0c5cb21081e2c8a044c33d0a0a312c0b181551f1e15ac23f84870916093c2a9844d08a2113c13b904d01120d640088c690796062c63e889b03922c9c2078b288317091c63a839308fe13cc24c85790d0e193c3a8870f09ba0d940ce8197065a062c6d4433d867631e415e8c608677113c2298f1518f20b246054091889a113c04889ed13be0ff44fa4091889a113c2008091172d0cd65bb89da86430eec7b2431f8b2608442b14319894e05f204fc09b013e0a1218ac1590b910c461a483a4802b3d4c00a430f808e33c2104c40704110c3604f802081fb057407e430786f2407217fc37706a90bf6013805285f3130c47d400f801e3f72176c00f0bd105d60078174828b003c0a2408f801e023a175c00f1cc10aae0078fb4850b003c7fd427d801e17aa127c00f1efd09360078f688497003c75e4021801e0082120c00f0925087676b8fa30add086e10d81b31a55086e6dd81b51a2d06960d28eb283b302ec15588310d5107364808d20834b06fc0e08d6e82430da4090401588060052042c5b9010905b62f2871282d3258c17e416780c614da011c02318c5051e00781c7001a3dda078c15b1b71028631b8e628123105c3ff403f9c8a001469a403d88ce10f200ecef1001b00f410e801d001a0244199403d807a1e8c01e821d02d205ac8078799007e2042048c16902d61e6201ec21d02d205ac3cc821d003a0244050803d0f8e0c1c45840a182d2059c0d28daa8123003446d81f50f8500f6006821d003a024401e87c28123003410e801d063a0c24456403d860a1eda00ec0a10aa2051a006c21d02d205ac3cc803d003a3d5c0b38433030a003410d401d843a05a400c80b5003a3d5a01fc1f301e1007610e900f02d23f640b5879903b20244316803d007e0534314815107e605b40b5823302ce05a476a88870fb2219c3d9885b0662112c07f8159003a223c1d482910d2a201200ec16d02d608cc433823f1116123c00e838901d23d3c32583f10e5a1d0c449403f9eae178c0b3842f030a086a01ec16b02d20874807879902ce092c2f18f57007a10bc01f403d843a05a40b58799201e092c7ab85e302ce00f4212803f830a1d5201ec47d043a05a40b58799201e123c40d824b0bc600740b38357007e2d7c41b803d105900fe23e848b0a6100f6223847d043a05a47ec816b0f32403c31481d9029a123c40d816d0466092c7ab83f30bc618b40a880910a72121417a83a71e320934127833b007a0a7442e87b710d21f7412080e902b203fc3708742807b059c0b4816b039a35647148de91c263a740da8057031e00f401f424f8bc61f843dd885f114a01e40ac80e90799093643687e5119222a42ef829d0689092e7ab816702d610cc0c2800d0ea90876420821d108a210c3fe81fb049605c440c424b82da059c0b48da7032a32ca10ec235046e20640b3816b0bc608745af42438c06186430042398c7641420f6c91312160ed448741eb80ca3bea0f0c5671271064e7b68a6082e712dc24d819309bd044625c811082430d7c741410786d20d7474340979d3639d41608d50812708fc31c853b020d023617c8310810b136418c407581d615ba00fc3fb05d9006e6b98d81041a3612007c01b063e048404b800f049e05cc1be8093101e01d4426801f03d6237200fc48d08f616ac04b800f07ba235422d824b052a025c04287eb0f8a0564080808d05ea0c9c44c88af080a007a0b9c08d0762025c00781728243025c04988de812f0234042800f091a11ec12783ad076a22fc3f7837d06fe03342d583dd11b21d2c33c86bb00ea213c40a81cf10c9023604287e7011a22d404988c702b6093c007837f019a0df4246847b119a16ac22d863b07ba230c08083fb1b72092c1424093801e3d5a046c00f07c60232042c097001e024c042812102e73d5c45d4121810a003c1d88f5711bd025e007824f0719024e0078469011b3d5c463400f812602340074093826e003a042c3ad076a22fa007cf750756021404b800f11760ec446f400f812e0eac04981e1010a003c126824f02420e0c06f88550c2a10f437e887103f6218a090c3ab0126078430781e1091a3fda04bc3ab010a0e2422d83ab0126078423d8489012e1854296409784960a5c1d583b501260784042848d08f61224241856b05d61f2c2f7809700f613ea04bc24b049e35741c58d54812702141d58899076a227a042c3ab012e119c042817303c2090c04283ab012e119c0b981e111461ed444e83350c6a048444a85d9012611241f981ed111a10c43ed815902021b7c11c41ed810a0eac04b846702e6) (q (ReplayFast.packedGroup 6 0x75e0eb8ca519fe09fc676438580fa01ec477425d8396097429a438188ea0632125c24b02a5085e2548216829702f41a24101820217640a5437f8c1605e203fc02d00fd0d964c783c086af0bac2b8434582e6081a1a1c3e707910cf62f28114867724cc74b4339833208441058e56861f0e6456f8ad7076a2b6a0e8c1d102a50c161138794808b0114020815285f30dec80c42d380d6054a168c2d115c22b72168c97112c10b3e15882af0a160fb2005c00b061d0b3600582f883c3002c0f0426f801625020e5c00b03950956005825484bb002c16640d1801603420d5c00b0355091e00589568427002c64341f98016084a0eac00b03a907c6005858c8323002c49c40b9801602e20bec00b191905e60058e7a82e7002c2c540c38016030a0b4c00b1ea1058e0058f0682af002c7694155801618c20a9c00b02ad02ce0598a64829f002c2c687868113002c1878270806727bc19e402987662f32005cc6d17f200cc014800b18e2054c4a980f7029e197c044414f8052113422880f187760ec45a2403388a21134014816312a600cc51d83b5146d00ce123816908a200a44a981530b2a00cc0448f61001631c407b8649019a1714123845303023de414a82f501e2066c16840f18052002c2268451089e2d0c5a289c3020203c2044c029089a114402acb3f076a2cf2019cc7d17e6002c638835f183e1924634402982a600a40a780f6805331b4044803300aa30dc0a980f703e22fe4634803b005205540b986da82ab0e2c317815502f2097462384b103122d9c7f441738cb211aa02ac1f918a500ce6368191186e00cc02a8c7c806709dc0be8c750066317202acbf918ba0e4401c86590eb605cc0a980f717f212841378011001631c47798055181505ce63a85c702e506460058c7113d6422201cc029007206440294089801631c419c85250c920222123c14f211107e684481f9048e0c6461b4247841a002c63889eb18f907e60058c7113d607e4167820d191e002c638813505a627ac12342d3801631c4226844f11c1091e63a839319220704123828b16d23efc7a042cf859e30da059c0b314ed0b4661e838b0a3909be2288453097e09d20f8c1f118d9091e5ff820d17e907c61408bf882ff1304275403388a2114c019417d98da0a2c5fc417987163c020b4c195033630ba08dc1ef03c6252a048c98b14f207bc58b4089889e1144123908104de3092041c4a1041a1e3a018c3b71795002e018844d01122cdc226844f006202245d18aeb07e61144229811b0016420404180911e0642340bf81f10012277c157833b0609024622784510016420408d844d006202245d18aeb08a6024478a8459038205a2041c44f08a2002c840811b089a00c40448ba315d60fcc31584530c2e0d145d7817d01223c5422c85f919060f2c644400b82360fcc315800b0c2e0d0c1a2808302f205f61c2814f82fa129c1674083823618ac1f9800b0c2e0d141a18083029e05e4168813902fa11e461342d18c5e3c5c253856e801711441f9814f00160b4481b877f209a04e2168c3f3001607c408d844d089e00c40448ba315d60b44048c09106ae42441698c41037a30c21abc459038a05a2168c3f3001607c4226844f006202245d184531e2a05a416883cb18ae04c41058c2485a33154098820b1845024660a8c03182606ec1e588a08017046c226844f006202245d18aeb08a602441a189df0b4e0b44781908d1d820cec004800b055e1dfc182cc110796304a168c44d011200c408d8aeb089e114c18282d121223c545af4305811200c422689df0122046c57583790efe412c19d830518050cee08c833a860b301c60042d1889a113c018808917462bac0b4817114a507c60a78f03211a04e208dc11b039312a479684870c2214d20b4cc3b079630f208dc44f07e6114408d8343068a05a40bc908101be0e020bcc0df048d05a60a78f5920fe04e208dc44d00620224041852b15d608ec4ef811b14a61134018808915d605c40bd808b1805046e226807712cd02260bc836502d2046c04180310c5e05542278453011226bc4cc853f137e0c140ec821d03be05c40c08c3b05a214720bcc44f006207c404883f3039230dc0a78ed702f20b3c09c41c983920fd4574817114a107265728171149d05a6227803106fe0d5c0e44163889a114c0b4816286ff07241b2c1531ec10cd6820818c83e32cd41fa8b328393046c4ed80310686278c2db863b089e27741828237138e19944e2411b889e00c41fd8ae9022e02445bb8153060a2e9c52883b502e203dc0708ecb187d020e018844f211203340f8811701120d0c182836503920cd41fd815b174a046c5d38083099a1b3208dc15b089e2e9c1da8cf50e76178408d80ff046e2d3a1b2c44d175614ec5d6863908a22e7c2db844f17462d2c332823716a10d16018844d089e0d145d18baf07fe2e5a0f8c1f1211200c4226844f06ca2e8c06f8b9707fe08ec5d74365a11200c422780df06af08ec1a2c34508160fd45d4434597360fe45ca41f1806226bc4f081f113310d0e018844d089e0cf45d78ba3080e277a19ec32d13ca0fe44ee433b838630aa196c3fb08262ea2182c031089a113c4e0426f9912084461e4247848e30b460b820d1835091e5bf8c590416310a0e4c30513c20fec5d240918062113c04881c9081a1d3a0e4c9dd07ea) (ReplayFast.packedGroup 6 0x364219ac00911d90ad619a82ac84f714545eb40f3890e0ab2061c3430185005e07983d706ea005c13d82b4866b141c1e4432d87ae0d4a190cd45057e39aa17bc27b0b9d0bbe05e8736841308241c142e380120b8a002cd23000a382a173c0fb1e8e0c2a171c921140e07d45764267890e099a16bc0092091077e17a81de85971044196400fa01e003a10ec58f04390b162958529003a090215bc6390c450a7600483ee851318cc17340c7818e1ae212ac0090cc508b6116825513d9085600e821482e3295c0b88a5883bf077c0f1428383e20e9a018c03117a904462bd8110821f005c087874684ab105c20d8bd6849f18cc2cc85ca849b121c286809902a908561268214845b11544c4822c80530ee41df8028848b11041ec83828187030c12a422d8282102c20689e484570f340aa42258a8e131210ec22b0409086e03682ae84270874664818f19750806115821283df18ec2ce85d30641079e0f381ef15b60ef458a41ef87720eec56f41ed83da07bc58a83b1160d07be0f783ad161507b658181ed15fd07e60b4818883df0eec0f6c3b515f9079e56a8b03077e2bfa0b1c47f090e17040b140d19e2603420f2c04701ed078e73c8f391a95077e16282b71a85046e2519068808f011c0778274822309140884099897a1702004c0090132046c0fb41d383aa2d820a8c2811cd1046e0f380090506077c233800909c6079c0a880990ad63b5c10d83cf0aca0b5c499811b03221e342ce839103ca0d2c0f681e303a5046e49982d703ce054404c801d049e3cb408d878c83cf026400484a303de0e340fc806703ce1be20f7c0990012128c7db81e7846e41a20dbc4a30a69054604c8009094606dc2b2856b03be138c77a80f71f06054407682ef04ea0a520f2c1e503de078c49f41df8132075c00441b78a060bda04cc0090132080414481df16be01ac07581e7003a06dc0c9815300ce02740d88285046e0e3a0dbc009013203ac0db81e683bf002404c80eb03ce39945b081b781ee064e0a8852703bd05260d286f50449046e2cc811b1d7d026604c8289076502660758009013239945b0893b0459026600480eb05120b5c7a489330132119c272904d0116423c1a28131047608d47c182e30332052480b8387036e064a04cc0091e92166c2e182891bf2026404581b7026e04c47c18f570cfd08b62a38e6516c208b2035c06b19550a2676b800885073e3c3cc809d127908b67d38eda843f0e740aa42158a2209020fbc1f7042906de0cd81b6843b066c0ca8dae84131c9c21e41f786fe3b7a0edc1791e21075e251859b09da0dfc29a41c383562d7a0e0c4a5032216aa0dac19103e20e0a0d4c4bf0cf505ee1c581aa82cf17c44b4410589520414297400d83223fda004c16700ea059c00685290a5608ec0458611001205ec11b81ad03520b5a006c16701d615cc0e0800902ce03ac0da821d05ae24cc00680091266022c82682350262084c02441b5a0820e34282906916e206d423c815502ae3e0c2e041c183c23cb2006c00d0f1a166475f41bf801609d20d4c1a90f1a171c1c841b5845e06b20d9c1f11e9d06a61c981b3037e34ba0b8c5991465059e00481e68147005c05140b3832602ca092c045030d026635a81c1216102063068154801b05c41c981a1192a06d46584009801203ac0ed81dd008202042b781250019020600480eb03ba076c020818d08ea05ec04c815101022d7c5b080f681030204092c60b0123076c0ee804107a1020647b808112f5012e020818c801b0cd42b740098096059c048800d046a00241d9409182ce012c075856f024a08240488ecb02f63ae400384751fb209c2006c04b01d615bc0b38fef001a07dc10f82cb02f6166425683ca801b012c075856f02ce3fbc6b5800d1aca171c0d286131eae075c0e1400d81d6071c006838f047a06a4116822f02fa077c0a8809d050a03da0b3c06316c2059c075808b046a308423f84871f060e7a104c289024907de11b80099d9605ec004909483af0a5c75c8fd90665070e2ba8d6b193e1dac0d0856101562442048c0910505034609786f4816b3ae414b40918386075a039cecb02f6001c1c0404b8a0a024430582370df200441e9906700960f440394091871a141428985330a6a41042a380d70ae611e425584a905ea0f9c11e8227035208bc06885c102fa3f6405a8fab0d2a022c04881f707ba0f8c53b839b134107de47e8a3b132e28e431b8208812310f404589a314822964048891514be29cc03b8411053a07dc6ad43e78a8e0e3411a86f900e60bec1f3439b80ee0e6c05080cd042207321f3c09902a50f8e31983e3133a082453843e394fa057475d899a87bb243c4748a7d12250f560ae871887a71b141e8c16903190a0e6a08d4d050632621e7c0a9015632540d98c96879b09e42df8240867316e438c419983320ce42678dfa81fb057407e861f0d5908ce1198148879735440e18e9a8497071c00681a9045a092a1c7c5ad071e06921e4c50b02a90ece681894687572ab482d439f8b8205521ccc07303b50e5e2828240872736fc0da8d1c87230f4c68c81b51b7908ce05381cc82e7055411981730b810e3e1c7839112f207cc5ec4391872207cc26d8b4087231ac44a7438f8b2e0e3c4c881f317dd0e3e2ce8597169207cc4aa438d845a01ac37c438b845a054a1c4c60b02a9)))) (q (q (ReplayFast.packedGroup 6 0x3fac2dc900d136626d40388181030617944d889a508520d2468583ec82e318ec475815d02ae103c151873d0e761df43b781710a26269c2cc8f450c3e17644da86ad049e1c5c4d884cd136603bc8028ff882e3090c2cc89a682af0c4c4754015942e00545074151852241d2018c06b01ea07440bd402980620c5c01483ae828b09ac1d4413d827a09fc1458cee827b3a841408d0082230e7426385890b8104160948156807f025c01f834281633d5c063905a813b37440a8809c814b08644ff409d87c63742019c03306a60b541d9408d934a264c4d689b7137604f44d44087887a0d62034ce531d4e08346fa4033942a0b54502401f81620442009c0470026029407a8f8d01b608dc10180df03aa118c0b6801d028a185c1bb818d09ca0d5c271801d028a185c1f982f5064e15a4148808120b6170424382ad003e02444b981b0803f06ac5af809d011a00cc00f8aee80670ba408280790725004e0238283064e119c02380a5003a037c07a80e101b6021c0da84e309ca15a4148831900d20df40f881c906b200cc0e586f502e2084c7a4878500260bea0e5c0d504361c320b8c90502e20dc20e4c34905da0e7a034c0df003a0ddc21e905b05da055404c848700d228ac1f8406987be0ac40348156836b011c03a419d841a11b20c6c4af0339051604788d6814b011c05285751dba138c0f28294814b011c052816d02890296023801d014a05167c1838300ea15a418540a587060d341c3842b069202942b78145095e3b2c00384f4807f083c01f40a58ad21394271832b070e0e0c0da80a5087a09040c68349025906de1f282ae833b0bac2b741999e3a32d40c78cc4831b138c2728209087a091410a418b833a33ca0b1cce919be0b0464c410f8b6e0f5200fcae715d22bac563801f135d023648e8917124624a4495808d124102765518aa115022a9c7b88a9c80ab072c1e5404780aa0d8c0e480eb008e182c30a8fa30a5614a402a801d047608dc232822b071215cc04e808b02d202642c4837d021d041600489a503d2264a05dcab916062c14552802f1591011e00e80550176138c2b282951d72128c7d18467008e03d40e9810502c609840ba850303960e641ce810703be0c8c5278b9b172a2e5c1fc821282c7074c087c00903da043a082c2950aca138c251801d01be08f413e810504d208ac13c85050721043e1b98cdd11f1011e7d380f7008e0e14321410582c606da05dc29900ab01543088ff703c2041202ac18d00aa02ec305835503160b7a05dc0550a6502d66ff8b0080ab06347d1801d064e159c2b580b5047614a429582370c2a182c115826f013a0f3402a8297059a0c8413a81f106fa1e2a02ac38700aa02cc0cc800913fd02d62b58567064e06347d182f5021e03d414b80b503a60e6405d823501be0c2400482199406285c500802f142902ee3408513047a086405d8f9b00663a241b88e910012171c50a43998d0204d410f823d087a02ec37e410f8ad6410419381be8177140c05d82ad20ca17c4087418d865638d204ec09107320e340be4013831a001c009809d07a3092c0c34397997633f41068cd6871733ec66a820d19710e066b38d37041a3462165c4450892112c5dd4219922a0f44487405584320e2c02a4033859600cc4ef89fb080627d2104c20908810c2e7d3814e86130e044a942f78c1e0bda165c2cb061509360b58396848b1794122412d8a120932068c12d01a104062038100840318a410041ef877607ba0b7c16f198224ac1848af6863701e449241bf9e660a5c7c181be85bf0a6414b833305be0984190421f86ee087a185c31b07b9010675c830b00810d661be83d906b10f8e675820d19a50f765d7840517d90f6634c838687a701e420a40b5816a1a521e8c8e9122629f447e4381947628d447e8a411e4a102c1b840a38f1602e405180e2843f07c410f419d8342067465a430d8fe6029c1c0426781f61e4c18541dd84ce23dc25481a70cea0bca0c3c14703b901063a08187098a0104179409b81360c321d7c3bd075e2f920d4cc2903510f3e114815286c70a647758294843f28bc1ec821f02410d560bc8ede845b004c0c6412183e20d52083c121020e0d8c0838e8e82433a240908e94828308b40a043cd9efa061a018c317005200c21b1c3631d010f2e1668240867b04bc2204169831205a42f38189030e04940b4801100260cf21c2c503036d0e06683875f1aa10b3e4958079136d06ce0a981b300d20b3a169c0a71219091e07782468113146c2d140218016054c044809b0041019e03382d282f72dc40bd41d583aa3bea067c0cf1e790d3e6a48c9905163532067c385019d0a0e075857083530b740a940778702266403b8904810f07540434175835209040ba828281e306441a7405592a603c402a43c98c1e14ca1dcc01305f50ece26b8b1887630ec403e807b11e50ec64ec807712c90eb61958532874703bc33d818c8723037c1c8828480ab01544a94391821e08f21c0c07d00f623a2178c4c105e10c860aa82cd0b810bee0088115008909ce75c83a3074a132417d401b80360e0410582111c49078e1c8827283bf077c19081e28737150c6eb43939a6a08346a843919e560b32097c12f02a50e3e23a8f84871729ec0ce81970bed0e0647f8dc286ff082c1088e0c86a7281456f84d515b90d0e6838d970582) (q (ReplayFast.packedGroup 6 0x2abc48c801508ce2aa407e8aa50036151c0e080128037001c19d4015800e254c54d8919002a27fa008c00712a608ec11b800913fe246454d89a7153a03fc0088015953e021455480d70675004648c895308ce2aa431d817a800f003400e8007046e3b5c00a80a10ad200440478467052205542da801b031a0244096905b060e185c00980c7015200240cc88f9142a284450380711415006e0508569000e0074008808f02aa0a442338237002a3fa477a80f51dae08ec006816903562d7c00d84870a22026482d8307145a185a00dc4e509c600740ba82410322004c0f6801a802302842b48007046e00547f48ef501ea3b5c006859b00521b140d5801116be0c1c00d8b5f0332281450a83bf013a284410f8f56805300c41784011852602842b482f5000e08dc00a8fe91dea03d476b823b099a00340b481ab16be001401485b50c4e12f404c84ed20b6129430b9059002210bc809878b20e900460088255012e0674174402982aa02041d386071eae0c3c00dc38b07020dcc7dc4015802a001c303800d050615a40c8818302a900560038237001a0a0c2b48015007a019c0c980ef025a06b200ac00704763b5c11b800d050615a413780150bea154c178801b011600a46cc8e47041608ca01ec1b11f0604b2014c009063e127427c851f0eba1d9c34e86ab007a00a4107820d1ae100f615c82d7031e0732014cda706fe35f200ac007046e08ec00682f50ad209bc0048005123a24bc48d81fb1c8e1674492846302da24ac494863b1fd61e5c02d40079dae001a008ca0514223fc450a4007805202cc05085690092052c07a80cd001a070478f801d03a600f400384bf05223ae40ab804b01c2036c0108011065e00540858284802b09b4515808680230a4425f84ed20b2166c17a85531eae404c2118151002206bc5af800501460ba40b1905703360a7400a8a0880971e2c034901320e900f607a823501be041406e80d90176051c0e14007809203d40e98029016602842b4814b038200f400380e1127a01a42339013009501a60a08441072e110c10980a7121100f601480a10ad201240a581c1007a119c009806901c602fc82d403d809203d40e980b3014215a40a580cd0382003400e859b007a027c1978f5708460ddc15683a5017205e405285f2817313b42e081551e5202961178b5f000a028c17282e902c602740cd811a814724845788aef062a2ba204fc09f05e6054c0d4806d06fa0f94159403d805202cc05085690092052c07a81c101c6012c05f8329074a01a2014c0b30142012407a803d014a11d405181d30051028e1ad80f50ad2070405181a302a2041400380b881470d6c19482e102a60cf40838111018500a60508049016600f41ad8569029603d400681c100960ca4014812101ca3f2431380a3020a04d416e8fa081470d6c3c5893d0189012e2b480e7065e3d5c09a804b014605541148099016302c40a940c586b6031404e898d034a079a062c373051e3a3a014c35b074a00a2052c59b06b615a40e0801d09da05d40bc8121020e04d4025402980520e6a025c441087e035c80983e1079e028a01ec35b0ad2052c0e0801d0522119c27184e5048200f47e4905b0c4e3d540628235020a0024052804b033103161ad8441047a04ec7ad8166807b0d6c2e0812102aa041c2f68135007902ce05085690092052c07a81c105ea003400e848708f207c4149817508ce0c9c00980b3020e04d422040b3838201a40658135025204c406281b3029101a63c58441028224f410980b300d1031657e81ed15fe2c0c492810f160901260508569009209bc10e80c5044e05e47c18172809302842b481c10091060e7c1809881430a0c006c0c1014207242b581830012003405241c981d607220c1c0a10305074603b8005147a23e2050cfa3014106362a380910d8a01ac0be40a18d2a0894050860b047605a40c6817c839f08c40fc41c9818215ca0dac3a7074a131c138417f894e05fa0c5c533066e3e64067413da0960be208dc009140903961a88f551f0501c618980708183011c0eb40ab87ae1e4a050c0a11f4603ac08d82f1033102a6022893c81433e8c0c5400d81d600340048a15001214cc11a8005142e144c4ff85990142035c4fe90131412039414487910dee02a476a846705ea15ac502887f04a204f2054c009142e08d428989ff0142166447c8cfb1bd60302050c009000a285c2cc88f91422028405580a9011632820c1c237001208ec00281831c4628420c6c38d0121060e50188f9140e03fc131863b1429032e06c80ca830311242238b9c82f7098c550417186362b92064c047095612a4251847902f605c434a80c9040d05ee0c58009140a27fc47c817b0092029c07a81d3069d05ee4ff83e31969032600488f9017a0324177904d061a282a0b8c47908ea08b410341579fb2250a046c3291db9013e2b58812800b00144db82a501ae3582002c9bb135e06344dc800502e226f2002c18d137223ac0ab818107e610241fb89b1136a17940028547012205ec11b8f47009e0fa41da8349136500164d288eb02ba264c31d815708aa26a40b4808d030600144d983b51f7a073a002c9a9134e022c1a583491eba3f9416289ab040a07ec002418d91d607d44c941818c76055c475815d054605ee39c86c30e7a1aec4d382371356055c4c989a90d36) (ReplayFast.packedGroup 6 0x8c0238c77003e31bc0128c5f0bf22fdc2258447088a307401e8c5b05b20e1c5da8bb3001a2eda01ec44b089200ec12d825904be31cc13b84b108de0dbc1088fcb1869009615e855e803f0094045801e806b317c27b82a680530194031804e804b04dc00fcc090027008c054803518f602cc24e8025088e111462f801318ce09242bc8a290e221c2432286a30da6007c19782d918b6031c62280290f26234462484f91dc611cc0e384b1031100a60548c5f003e009463d80b30026319c19782d9006a28a43858731013e31bc1ef8028806f2e7c09f89f28053316c6338a290e121b4c0638c450892011449e8c73202a2fda00fcc7b016600d40098c6714521c2c398809f18de00a401a80a918be112c2238449003e2f240448bb2803f02cc01a8c7b0026319c51480a918be1c2c398809f18de007c2258447089210c4217803d17c22ee44f88515065200da01ed05b05b2072a00fc44b088e007c2118b8f030200b616c905a8053109c211806c803f112c2248b9301122e2a009c0a918be00d4059804718f611240098c6f0bf20b2450d87330ec61db4624801f0f2600345cd83491741007e222801b813a2e5a009c0a918be0094223844507ae004c1978b7b05b231ac0618c5a802702a462f80ab1892015c05984f907ae1b2c06a801b006a31ec24e802503e231ac0a78a2f183a00ac00982d90652316c05d8c73075605fc628801f1889004e00982b50742054a00dc0a918be00d4059802518f630d404082c918de006c63380ab189200a4344869d20ba0884016879518a100b663d8c35004a02cc01a80a918be020400d8c67059231bc014868f0ed20f5c0e28447088a020c28a802d17d22f4478289f7006f01e44c2402d87ae0292014cca71dd230741068377006e314200dc02d088e28a40148709007a307438e820d18a202f4100801b18d603042e38c7309de15a40aa40c1889211141e240bf860a3142054c0b30582020204ec447089211145cf8349174500d60608c6f06b602cc63d809d019202fc01a8c5f145a02a419685891f9100d61ad844b019600d461a40cb84461bac349849d038a148a064cc6b06da3072063c44b08921aca062c2c118bd030663d836918d502e602c844b088e0afc4a280b881771124222827f0b8e0d944bb40b3808e31da058c44b089211141408a18813f0b2450d4043889211141e14025808e31dc012803f04ee112c2248c5b18e62fdc01d82590db61a4c76b8759186900fe1488c72804b31ec635809f17ee010c1b6835f06d230746338c6f0152009462f844b007d02a616c879b01e628b2021c09f18f631ac2e382770896111c224844507821c6c3688707044628a462f8c6705b240a40218c49059206f463783d715e9027e63d8c5b18d6171c13b8449088a265204dc1c516d1010e224844501360c9c1928043173e0d245cb409b8896111c2248b8d171e0d245c5409988961114048832706562e4403d896e812f140c054404f9892017462f4047808e027c027809918f6025c01180c9088e11146048c1d18d631bc15f836905421bac37386930e6610742fa907f186a026c5f88c72813715ac0af852e812f31ec04c809f0046032402780b1017602cc12e8c5b1812307463580c501360d7c63381f105fe16fc060824d18e6025c62440c598d6030e1408bf68137112c224809b1892017437186d312ee095c63984b11e61026e28280cf0a6a10d404d40bb819202cc04f804f013231ec2258447183a087c6048c6b18ce01641af8a290e161b9415384f3015102ce2b385d4813f02c462f404f8162317c63d80990166013c604809f0d1e1b9c150805d057e312405d8c6e813f008c604809f009d02ee83984ab09f9027e39980b918de133422584451dda00240528bf7014e027c49540b9888e111415f841e809f013c01140b386da31aa027cc730ad6057c02740b18046140c06480a981d600242258449088a14c429a801d014a17941158af306522c1a052c44b088e111457a83291619012e02c82a10cb6012a051cbf701430a2c635409f920e108c4b5409d943e319a04dc447088a3e643b98bce8133001c04c405180a20266045823b0a650146004850500a205ac22584470136022c04e8329207a026457a409d81d600242238449088a2c1c58685f1019208aa04dc959018228fa04cc5f10ddd025e4bb875300b90246225844506560c9c57b4043888e1114586898303e62fa201fc00905a5008601081351ead00867ab84270862010c01084671f3214cc11a86a7026e002405d87770b22020419a8d1503b200fa021c02108ce3e64048838f1f0e119419281be80433d5c09a8431084e008476a8043000e0cc41338d14808703dc0768f99046a078a010c09701de007407b812f01b203740958043013600840da8481145d025e07783a5075216f4072409188623e642d6408f82b20402044c0ef05b20b74058408782b21052042c1db0c0e3e1a040c00705c501d603a81a1032a383a03acce7032e3312038c00916d101b61d88171000901a614582fc80b70b64786404b804a050a01ec49f0e221c1c3498771007a05da024c133027900f628d87808063045c0454029842212742bc836702061c4438386930ee20224367401b8c5a0d1200ac5bf0289004e03681b6802306140ee400d8bca1afa003c00d00ea0024008800712a6))) (q (ReplayFast.packedGroup 6 0x2fdc4fc802718ce004c23b84a9095a31dc61a819f00321a2434886d10cae014c02d80010069006600d883d1892082c05f401384ee002c0118bf713f2319c01f8011001a112422280190052004c62f902905b20b1c78a8c4918ee0f5c637836b07861c94349801b003b423461a401b83762da200cc00d001627e46338585089211143738721050e0f0a009c01100ba3124009805118ed004e006800b13f2319c2c2829f057a31bc1ba85ae8017307400c8011003a004c00d812700160aaa00dc0111df6004e008800d00be01843868eb1206e00a4633801318a100660018c5a802f129425f904e80072fdc0088c6b003231cc13f89770daa1b9401480031de6307436d865900760684034400398d600340018c67002231bc5fb8017183a0de421c401980320d6c63580b117ed00660018c67203a0032001cc6b00220034001835d06c230740248c6e8007112422280030e121c7406183c28007112c223844906820cfc001846f04be1b5c39080c30085005603c808080273b240124011801a0044639801318de008c604801501020b2400f8c76802b30240098c6f18be0afc040401181460042009c00d002631dc30785330046004c63b80110ad6028c63940139812005461a81c50026144c225844517ee029c495808d124500560088bf7001a12b413b80a118e6005462d828118d5005625f84ec80270044009802304ee0cc2009c023002209dc604800d08960cdc009801906b60dec2118375183a005463389490e161b94111802d18bd00660088c09001a006400d8c5f018a00ac61a80310aee16142c3829b18a100c6057800c8057112c11186d10eba1bac3498661093e07143fd807f03ea3b9a00dc425004631ac00682d905b6316c078827f18e500660118c6b002230242238015011203145ca83bd174d0056223844913e2060403c897c8027008c13b8021066d004600680230022011c1938015079231dc6048013183a00440118037007a011c193801518d600642238445003610ac21a8bed0a2a2fa200dcc09002630740088023006e00f40238327002a0064223844500362f3c5e9842d04f5006e6048013183a00440118037007a011c1938015003200340258613086d006608b802b088e11145d18bab085a10ac5d78533172e31dc1b0851718ce00641eb8c5e802b00c4008804704c2007401e8c09002600dc60e800d088a31bc5e18c6b0f3e00541d2836b0b0202e462f81a718ee0b2400d4047807a3024011801101320cca01ecc090026008c00880370896111c353832b1f320eb463b803d177e2e3c28a8bc0806f30742258447006e1a9c02789d7171e046463784231716034c023404f8896015402788f080ab112c03e8079124500de0408445006e23d4027c07b000900de222807d059d00c60088023181211242228031006e112c224832513ce2e3403c896c80630044011844b088e1124018804f064a109c5dc404f888e11242228bdd059610b41938b9f17ce14cc15d8be280630044011801318de00c4225844906560c947cc8533171a034409c403d884e0992008c013183a008c604800d0896111c22484450022013c63781191396274c4e887d513920ca415f82c918be31dc15484a92042179401e404f8022004c60e8c09009e31ac02a805716ae30744e480d31655015e223805700f2274402589cc80af111c4ae804b12b50156223842313a22d6403c895c809f0044604844513a62d6c03c895e8023004c60e8c09088e1114008802116f62d6c2158b6d18d6012e006836118ce16141eb80c5207631da008c01118de008c0098c090896111c09c810d16c60b645ac82bf18bd0046637802300263024006844b088e012c7cc8139029a04345b1832916b200441648c768097004c223844504ca2dea018c3f3088e1124222826517b90066150865b2045005e1b580b08027008c6048013003200342258447088a3c0c00b8c3518ee071456c8adb15a6109419482d08033302400980171812013c6374017889611140048adb15a60ca40c540139812004c00b800918de2fdc604803118ee006462f82bf0095005e6048017001a2fdc01f837b00ae015461a4057801a026c63b809905ed0156781800c802f003400b8056809f31dc018c2c90101005e00686890da200c462f82d9008e1c1c34e9029189206e4027801720ba31dc254809100dd005e0068221213e31440ff81fd068e184c00b8c66809f1a24368803118be40a462481b905b2112c2228c6f003231dc1648f571721006616c800d09520b1c048902120f6006476c8605206e16141ce8054808f112c4a68b3100f62a8a009cc5b0046003402784a500261b6c349805918ee011c2b58c5f0c224082009c01317ed01665fb800d0eb2015e7818c34809f31cc25a89770c821d440278c771e822fda027cc7312ee00342548047012e317a023c00d0daa1b94225844700b20a8415382bf09e6085c637403d866e0cc47cc82db0456273a018c00d08960a8402e8223057e312463b8c6f0952183c83440258afa02dc1a3401f8a061844161401388961124346400d98f6007c1e3801f0026011c63d8447088a302463b8c6f0bf200343978024801b004c6048c7b008e31dc00f8c6f0bf2111c222800d004b00c4210400d98f6011c63b801f18de009462f801318121cd43ba800d026207aa006cc7b0c82) (q (ReplayFast.packedGroup 5 0x28442a98fef0c7200042ed8a170476001407f826301010006006823f000e002400588f90006284448187390aa60c747f786390002155c2ac82b6801b001c004800b0aa63fbc2dc8a008017002400381f50aa63fbc48c800b12620034002891b001200bc11a891c801b002400381f5001624c448c85531fde000c49584d51a2a056c22e841303de0ed40848011124e3e0c06680e101b6047c0a380f90e19002e004800703ea24642a98fef000624ac26a8d1501d608ec11b800503de0044137800b076a249c0778f8301c2036c0a3800f030e1c3475c806706220452005c0070aa63fbc26a8003001207d4495823b000a07bc0088237123a246c0fd8bfb1caa24a404281f702d9000e0058007000607d42a980091fde135476a86a71eae246448d82f512460fcc04085b90a761a144988237084a247404989288017001c00181f50aa603ac00484ef006601d47f7891f123601cc75c801312460c04005892704e60e8c1238f571f0628bc1ed8044801716e41db80e9051a094c00540038012003450b8007142a18e401088f913fe00142cc801514aa283c0408003011d0056004800d142e28544ff8021000a001c50580d3083204240e88122801b002450a823b046e00140408a0313fe118c47c80031402021c0064007801200540038a12802b002400b800716322aac11a8005046e2c6c55f85b9125a056400c84ef00662b7403a824f009a004c3c18af90cd202541818015015900660048017000e00644c38235000a24b40ac8b19046e2c6c3198aab0b323b543538f5705ea2be41f9808b0102025403c8101161e29542f88113160216b40be80d31a4e06541ca40198012005c003892d1a2a2c645558235000a08dc58d80eb08ba03f41da8b0116123e0c07080db028e0f4200bc0070012005c002823b16322b3458d8aab005e2afa00bc007001234547f78acd125a03fc00c8b130c76006c0b78017076a2c2404080791f2e047200dcfd91d720b9a00cc009125a05645668117066a08f455f846301020f4c0064017801224b40ac8fef162605bc31d84610e7a1aec3be8fef00120cd455f8239032e4032009c0171d72004c1734017802e08ec0b44013808208dc00980fb002f06240e781248027143c035822f02f9004600480b4801b001c00481648017066c0d08de4800300043a4400380ee01e4002400198d6000c62d8bf7000231cc0068023000e005a000c011001a0074145819f00e2003400589f918ce161401380130046112c2238449088a1a2434886d10cae1c8c01c805307863114000835b06d605846378c5f20760a9c27b8c768027008c0058011001a112c2238277007e) (ReplayFast.packedGroup 2 0x3855301d600240018d151fde002c5088001076a0eec5068a0b01de3e0c7b080e101b6003c0c381471d720e8c188824b0771000600580090002280c002800b001223e40018a1102ba001c2a98fef066a0c7419c8a00800b08dc50b4001800e002400588f90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22523 : (runProg 6 (evenMask 217) (s22523,get4 s22523 0) p22523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s22523 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4204 u84 84) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1260,(R (R (R Z5195 u84 84) u86 86) u91 91),Z1260,Z1260⟩,⟨Z2355,Z6032,Z2355,Z2355⟩,⟨(R Z3202 u30 30),Z7291,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z270,Z4580,Z270,Z270⟩,⟨Z1827,(R (R Z5313 u86 86) u90 90),Z1827,Z1827⟩,⟨(R u113 Z2531 113),Z6624,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R (R Z7754 u34 34) u98 98) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4772 u72 72) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2036,(R Z5400 u86 86),Z2036,Z2036⟩,⟨(R u113 Z2731 113),(R Z6882 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3692⟩,⟨⟨Z917,(R Z4891 u72 72),Z917,Z917⟩,⟨(R Z2185 u108 108),Z5783,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2940 113),Z7069,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4276 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1447,(R (R Z5213 u84 84) u102 102),Z1447,Z1447⟩,⟨Z2371,Z6136,Z2371,Z2371⟩,⟨(R u63 Z3239 63),(R (R Z7413 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4617 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1893,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1893,Z1893⟩,⟨(R u49 Z2550 49),(R Z6730 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7795,Z3524,Z3524⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2052,Z5469,Z2052,Z2052⟩,⟨Z2776,Z6916,Z2776,Z2776⟩,Z3729⟩,⟨⟨(R u24 Z989 24),(R (R Z5071 u84 84) u124 124),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2231,(R Z5806 u102 102),Z2231,Z2231⟩,⟨Z2984,Z7171,Z2984,Z2984⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4314 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5234 u84 84) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),Z6228,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3318,(R (R Z7593 u34 34) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),Z4672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1934,(R (R (R Z5350 u86 86) u91 91) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2624 113),(R Z6763 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨(R u15 Z731 15),(R Z4807 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2105,(R Z5569 u90 90),Z2105,Z2105⟩,⟨(R u127 Z2834 127),(R (R Z6992 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩,⟨⟨(R u24 Z1089 24),(R (R Z5106 u90 90) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2263,Z5831,Z2263,Z2263⟩,⟨(R (R Z3068 u91 91) u124 124),Z7200,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4448 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1796,(R Z5292 u84 84),Z1796,Z1796⟩,⟨Z2479,(R (R Z6540 u34 34) u98 98),Z2479,Z2479⟩,⟨Z3380,(R (R Z7734 u34 34) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z500 76),(R Z4721 u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z2010,(R Z5381 u86 86),Z2010,Z2010⟩,⟨Z2673,(R (R (R Z6841 u34 34) u68 68) u98 98),Z2673,Z2673⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4865 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2140,Z5762,Z2140,Z2140⟩,⟨(R u24 Z2878 24),Z7018,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3813⟩,⟨⟨(R Z1181 u95 95),(R Z5162 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2331,Z5856,Z2331,Z2331⟩,⟨(R u127 Z3151 127),Z7258,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4224 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1286 u90 90),(R (R Z5200 u84 84) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2359,(R (R Z6063 u34 34) u98 98),Z2359,Z2359⟩,⟨Z3211,Z7329,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4592 u102 102),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1837,(R (R Z5318 u86 86) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2535 113),Z6672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R (R (R Z7759 u34 34) u98 98) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4777 u72 72) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2040,(R Z5405 u86 86),Z2040,Z2040⟩,⟨(R u113 Z2739 113),Z6893,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3699⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R (R Z4899 u72 72) u124 124),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2189,(R Z5788 u124 124),Z2189,Z2189⟩,⟨(R u113 Z2952 113),Z7100,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1479 94),(R Z5218 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2380,Z6156,Z2380,Z2380⟩,⟨(R u127 Z3254 127),Z7462,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4626,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1911,(R (R Z5336 u86 86) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2572 113),(R (R (R Z6738 u34 34) u68 68) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3547,(R Z7847 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4794 u72 72) u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2064,Z5502,Z2064,Z2064⟩,⟨Z2781,Z6933,Z2781,Z2781⟩,Z3735⟩,⟨⟨Z1063,(R (R Z5075 u86 86) u91 91),Z1063,Z1063⟩,⟨(R Z2240 u108 108),(R Z5810 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3012 u124 124),(R (R Z7178 u34 34) u98 98),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4344,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5274 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6311 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,Z7601,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),Z4682,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1944,(R Z5356 u86 86),Z1944,Z1944⟩,⟨(R u113 Z2635 113),(R Z6775 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R u15 Z741 15),(R (R Z4811 u72 72) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2110,(R Z5585 u90 90),Z2110,Z2110⟩,⟨(R u127 Z2846 127),(R (R (R Z6996 u34 34) u98 98) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3769⟩,⟨⟨(R u24 Z1130 24),(R Z5148 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3092,Z7221,Z3092,Z3092⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4482,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1800,(R Z5298 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2509 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R Z7740 u34 34) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4751 u72 72) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2022,(R (R Z5385 u86 86) u102 102),Z2022,Z2022⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z6846 u34 34) u68 68) u98 98),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4873 u72 72) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2148,(R Z5766 u124 124),Z2148,Z2148⟩,⟨Z2891,Z7033,Z2891,Z2891⟩,Z3823⟩,⟨⟨(R u24 Z1188 24),Z5172,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z7266,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4242 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1308,(R (R Z5204 u84 84) u86 86),Z1308,Z1308⟩,⟨Z2363,Z6072,Z2363,Z2363⟩,⟨(R u94 Z3221 94),(R (R Z7361 u34 34) u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z300,(R Z4600 u102 102),Z300,Z300⟩,⟨Z1850,(R Z5322 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2539 113),Z6712,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3495,(R (R Z7763 u34 34) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4781 u72 72) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2044,(R (R Z5410 u86 86) u124 124),Z2044,Z2044⟩,⟨Z2750,Z6902,Z2750,Z2750⟩,Z3706⟩,⟨⟨Z973,(R (R Z4903 u72 72) u124 124),Z973,Z973⟩,⟨Z2197,(R Z5792 u102 102),Z2197,Z2197⟩,⟨(R u113 Z2958 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4298 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1483 94),(R (R Z5225 u84 84) u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2387,Z6176,Z2387,Z2387⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7481 u108 108),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1920 u102 102),(R (R Z5340 u86 86) u91 91),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2594,(R Z6749 u68 68),Z2594,Z2594⟩,Z3564⟩,⟨⟨(R u94 Z714 94),(R (R Z4798 u72 72) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5551 u90 90) u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6944,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3745⟩,⟨⟨(R Z1074 u86 86),(R Z5081 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2245,(R (R Z5816 u102 102) u124 124),Z2245,Z2245⟩,⟨(R Z3016 u90 90),Z7185,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4396 u90 90),Z164,Z164⟩,⟨Z1765,(R (R Z5280 u84 84) u102 102),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6411 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z7622,Z3351,Z3351⟩⟩,⟨⟨Z476,Z4693,Z476,Z476⟩,⟨Z1989,(R (R Z5373 u86 86) u102 102),Z1989,Z1989⟩,⟨Z2658,(R Z6791 u68 68),Z2658,Z2658⟩,Z3642⟩,⟨⟨(R u79 Z751 79),(R (R Z4823 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2130,(R Z5676 u102 102),Z2130,Z2130⟩,⟨(R u127 Z2852 127),(R (R Z7000 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩,⟨⟨Z1167,Z5152,Z1167,Z1167⟩,⟨Z2317,Z5844,Z2317,Z2317⟩,⟨(R Z3096 u28 28),(R (R Z7248 u34 34) u98 98),(R Z3096 u28 28),(R Z3096 u28 28)⟩,Z4132⟩⟩,⟨⟨⟨Z247,Z4500,Z247,Z247⟩,⟨Z1814,(R Z5303 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2522 49),(R (R Z6556 u34 34) u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3418,(R (R Z7744 u34 34) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z551 79),(R Z4760 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2028,(R (R Z5389 u86 86) u102 102),Z2028,Z2028⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6864 u68 68) u108 108),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3682⟩,⟨⟨Z875,(R Z4880 u72 72),Z875,Z875⟩,⟨Z2159,Z5773,Z2159,Z2159⟩,⟨(R (R Z2909 u88 88) u128 128),Z7037,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3842⟩,⟨⟨(R u24 Z1195 24),Z5178,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2347,(R (R Z5914 u34 34) u98 98),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7276,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4254 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5208 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2367,Z6108,Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z7382,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4608 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5326 u86 86),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u49 Z2543 49),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R (R Z7767 u34 34) u98 98),Z3505,Z3505⟩⟩,⟨⟨Z689,(R (R (R Z4785 u72 72) u86 86) u90 90),Z689,Z689⟩,⟨Z2048,(R (R Z5415 u86 86) u124 124),Z2048,Z2048⟩,⟨Z2769,(R Z6912 u108 108),Z2769,Z2769⟩,Z3722⟩,⟨⟨Z980,(R (R Z5064 u84 84) u102 102),Z980,Z980⟩,⟨Z2212,(R (R Z5800 u102 102) u124 124),Z2212,Z2212⟩,⟨Z2978,(R (R Z7136 u34 34) u98 98),Z2978,Z2978⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4304 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1536 94),(R (R Z5230 u84 84) u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2396 u102 102),Z6200,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3269 63),(R (R Z7589 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4658,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1927,(R (R Z5345 u86 86) u91 91),Z1927,Z1927⟩,⟨(R u49 Z2610 49),(R (R Z6759 u68 68) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3574⟩,⟨⟨(R Z719 u80 80),(R Z4803 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2083,(R (R Z5558 u90 90) u102 102),Z2083,Z2083⟩,⟨Z2806,Z6967,Z2806,Z2806⟩,Z3758⟩,⟨⟨Z1082,(R Z5085 u86 86),Z1082,Z1082⟩,⟨Z2253,Z5823,Z2253,Z2253⟩,⟨(R u63 Z3025 63),Z7193,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4420 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1787,(R (R Z5284 u84 84) u102 102),Z1787,Z1787⟩,⟨Z2467,Z6448,Z2467,Z2467⟩,⟨Z3359,Z7629,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z486 76),(R Z4704 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z2004,(R Z5377 u86 86),Z2004,Z2004⟩,⟨Z2667,(R Z6815 u68 68),Z2667,Z2667⟩,Z3649⟩,⟨⟨(R u15 Z760 15),(R Z4860 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2135,(R Z5756 u102 102),Z2135,Z2135⟩,⟨(R u24 Z2866 24),Z7010,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3799⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z5158 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2327,(R Z5850 u124 124),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z7254 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨Z262,Z4568,Z262,Z262⟩,⟨Z1823,(R Z5309 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2527 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7750 u34 34) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z618,(R (R (R Z4768 u72 72) u84 84) u86 86),Z618,Z618⟩,⟨Z2032,(R Z5394 u86 86),Z2032,Z2032⟩,⟨(R u49 Z2707 49),(R (R Z6876 u68 68) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4887 u72 72) u124 124),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2172,(R Z5777 u124 124),Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z7050,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3858⟩,⟨⟨Z1235,Z5186,Z1235,Z1235⟩,⟨Z2351,(R (R (R Z5992 u34 34) u68 68) u98 98),Z2351,Z2351⟩,⟨Z3194,(R Z7285 u108 108),Z3194,Z3194⟩,(R (R Z4192 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4208 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5196 u84 84) u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2356,Z6036,Z2356,Z2356⟩,⟨(R Z3203 u30 30),Z7292,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z272,(R Z4584 u124 124),Z272,Z272⟩,⟨Z1828,(R (R Z5314 u86 86) u91 91),Z1828,Z1828⟩,⟨(R u113 Z2532 113),Z6628,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R Z7755 u34 34) u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4774 u72 72) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2037,(R (R Z5401 u86 86) u124 124),Z2037,Z2037⟩,⟨(R u113 Z2732 113),(R Z6883 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3694⟩,⟨⟨Z922,(R Z4894 u72 72),Z922,Z922⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5784 u124 124),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u113 Z2943 113),Z7080,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3863⟩⟩,⟨⟨⟨Z35,(R (R Z4278 u86 86) u102 102),Z35,Z35⟩,⟨(R Z1469 u30 30),(R Z5214 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2375,Z6140,Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z7421,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4620 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1894,(R (R Z5332 u86 86) u90 90),Z1894,Z1894⟩,⟨(R u113 Z2568 113),(R Z6731 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,Z7806,Z3525,Z3525⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4791 u72 72) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2055,Z5472,Z2055,Z2055⟩,⟨Z2777,Z6919,Z2777,Z2777⟩,Z3730⟩,⟨⟨Z1025,(R Z5072 u84 84),Z1025,Z1025⟩,⟨(R Z2236 u108 108),(R Z5807 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z7172,Z2990,Z2990⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4318 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3320,(R (R Z7594 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1938,(R (R Z5351 u86 86) u91 91),Z1938,Z1938⟩,⟨(R u113 Z2632 113),(R Z6766 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R Z4808 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2107,(R Z5572 u90 90),Z2107,Z2107⟩,⟨(R u127 Z2837 127),(R (R Z6993 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩,⟨⟨(R u24 Z1092 24),(R Z5109 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2264 u12 12),Z5832,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3082,Z7201,Z3082,Z3082⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4456 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1797,(R Z5294 u84 84),Z1797,Z1797⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R Z6543 u34 34) u98 98),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3392,(R (R (R Z7736 u34 34) u98 98) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z510 u90 90),(R Z4724 u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z2015,(R (R Z5382 u86 86) u102 102),Z2015,Z2015⟩,⟨Z2679,(R (R (R Z6842 u34 34) u68 68) u98 98),Z2679,Z2679⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4868 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,Z5763,Z2142,Z2142⟩,⟨Z2880,Z7020,Z2880,Z2880⟩,Z3814⟩,⟨⟨(R u24 Z1183 24),(R (R Z5163 u102 102) u124 124),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2338,Z5857,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z7260 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4232 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1296,(R (R Z5201 u84 84) u86 86),Z1296,Z1296⟩,⟨Z2360,(R (R Z6064 u34 34) u98 98),Z2360,Z2360⟩,⟨(R u94 Z3212 94),Z7330,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4594 u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1838,(R Z5319 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2536 113),(R Z6679 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R (R (R Z7760 u34 34) u98 98) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4778 u72 72) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2041,(R (R Z5406 u86 86) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2743 113),Z6898,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3701⟩,⟨⟨(R Z966 u84 84),(R Z4900 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2191,(R Z5789 u102 102),Z2191,Z2191⟩,⟨(R u113 Z2953 113),(R Z7102 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4292 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1480 94),(R Z5219 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2381,Z6164,Z2381,Z2381⟩,⟨(R u127 Z3255 127),(R Z7469 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4632,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1912,(R (R Z5337 u86 86) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2574 113),(R Z6745 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3551⟩,⟨⟨Z704,(R (R Z4795 u72 72) u86 86),Z704,Z704⟩,⟨Z2073,(R (R Z5542 u90 90) u102 102),Z2073,Z2073⟩,⟨Z2790,Z6939,Z2790,Z2790⟩,Z3739⟩,⟨⟨(R Z1070 u86 86),(R Z5076 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,(R Z5811 u102 102),Z2241,Z2241⟩,⟨(R (R Z3013 u90 90) u124 124),Z7181,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨⟨Z148,Z4348,Z148,Z148⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5275 u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6312 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7604,Z3327,Z3327⟩⟩,⟨⟨Z455,Z4684,Z455,Z455⟩,⟨(R Z1950 u34 34),(R Z5359 u86 86),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2636 113),(R Z6776 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩,⟨⟨(R u79 Z747 79),(R Z4812 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2112,(R (R Z5621 u91 91) u102 102),Z2112,Z2112⟩,⟨(R u127 Z2847 127),(R (R Z6997 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩,⟨⟨Z1141,Z5149,Z1141,Z1141⟩,⟨Z2300,Z5839,Z2300,Z2300⟩,⟨(R Z3093 u28 28),(R Z7222 u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R (R Z4044 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1808,(R Z5299 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2510 49),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R (R Z7741 u34 34) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4752 u72 72) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z2024,(R (R Z5386 u86 86) u102 102),Z2024,Z2024⟩,⟨(R Z2696 u84 84),(R (R (R Z6847 u34 34) u68 68) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4876 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2149,Z5768,Z2149,Z2149⟩,⟨Z2897,Z7034,Z2897,Z2897⟩,Z3829⟩,⟨⟨(R u24 Z1189 24),Z5173,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2343,(R Z5864 u124 124),Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7270,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4244 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5205 u84 84) u86 86),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2364,Z6080,Z2364,Z2364⟩,⟨(R u94 Z3222 94),Z7371,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4602 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5323 u86 86),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u113 Z2540 113),(R Z6713 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R (R Z7764 u34 34) u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2045,(R Z5412 u86 86),Z2045,Z2045⟩,⟨Z2753,Z6904,Z2753,Z2753⟩,Z3713⟩,⟨⟨Z974,(R (R Z5057 u84 84) u86 86),Z974,Z974⟩,⟨Z2198,(R Z5796 u102 102),Z2198,Z2198⟩,⟨Z2961,(R (R Z7131 u34 34) u98 98),Z2961,Z2961⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4299 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1499 u95 95),(R (R (R Z5226 u84 84) u90 90) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2390,Z6184,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z7482 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4644 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1922 u102 102),(R (R Z5342 u86 86) u91 91),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2595 49),(R Z6751 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3566⟩,⟨⟨Z715,(R (R Z4799 u72 72) u90 90),Z715,Z715⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5552 u90 90) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6945,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3746⟩,⟨⟨(R u24 Z1077 24),(R Z5082 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2247,Z5818,Z2247,Z2247⟩,⟨(R (R Z3017 u90 90) u124 124),Z7186,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4400 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1770,(R (R Z5281 u84 84) u102 102),Z1770,Z1770⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6412 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7623 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z478,Z4694,Z478,Z478⟩,⟨Z1990,(R Z5374 u86 86),Z1990,Z1990⟩,⟨Z2664,(R (R (R Z6808 u34 34) u68 68) u98 98),Z2664,Z2664⟩,Z3644⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4824 u72 72) u90 90) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2131,Z5694,Z2131,Z2131⟩,⟨Z2859,Z7001,Z2859,Z2859⟩,Z3794⟩,⟨⟨Z1168,Z5153,Z1168,Z1168⟩,⟨Z2318,Z5847,Z2318,Z2318⟩,⟨(R Z3097 u28 28),(R (R Z7249 u34 34) u98 98),(R Z3097 u28 28),(R Z3097 u28 28)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨Z249,(R Z4556 u102 102),Z249,Z249⟩,⟨Z1815,(R Z5306 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R (R Z7746 u34 34) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z556 79),(R Z4761 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2029,(R Z5391 u86 86),Z2029,Z2029⟩,⟨Z2700,(R Z6866 u68 68),Z2700,Z2700⟩,Z3683⟩,⟨⟨Z887,(R (R Z4881 u72 72) u124 124),Z887,Z887⟩,⟨(R Z2162 u34 34),Z5774,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z2910 u88 88) u128 128),Z7038,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3847⟩,⟨⟨(R u24 Z1198 24),Z5179,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2348,(R Z5934 u108 108),Z2348,Z2348⟩,⟨Z3175,Z7277,Z3175,Z3175⟩,(R (R Z4189 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4256 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1363 u28 28),(R (R Z5209 u84 84) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2368,Z6120,Z2368,Z2368⟩,⟨(R u63 Z3233 63),(R Z7389 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4610 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1871,(R (R (R Z5327 u86 86) u90 90) u91 91),Z1871,Z1871⟩,⟨(R u49 Z2545 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7768 u34 34) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4786 u72 72) u86 86) u91 91),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2049,(R Z5416 u86 86),Z2049,Z2049⟩,⟨Z2773,Z6913,Z2773,Z2773⟩,Z3725⟩,⟨⟨(R u24 Z982 24),(R Z5068 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2214,(R Z5801 u102 102),Z2214,Z2214⟩,⟨Z2980,Z7137,Z2980,Z2980⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4306 u86 86) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5231 u84 84) u90 90),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2397,Z6204,Z2397,Z2397⟩,⟨(R u63 Z3270 63),(R (R Z7590 u34 34) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4660,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1928,(R (R Z5347 u86 86) u91 91),Z1928,Z1928⟩,⟨(R u113 Z2621 113),(R Z6760 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z726 15),(R (R Z4804 u72 72) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2084,(R Z5562 u90 90),Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6968,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3759⟩,⟨⟨Z1083,(R (R Z5086 u86 86) u124 124),Z1083,Z1083⟩,⟨Z2254,Z5824,Z2254,Z2254⟩,⟨(R u63 Z3037 63),Z7195,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4434 u91 91) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1788,(R Z5285 u84 84),Z1788,Z1788⟩,⟨Z2475,(R (R Z6535 u34 34) u98 98),Z2475,Z2475⟩,⟨Z3372,Z7631,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z489 76),Z4710,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z2006,(R Z5378 u86 86),Z2006,Z2006⟩,⟨Z2669,(R Z6817 u68 68),Z2669,Z2669⟩,Z3651⟩,⟨⟨(R u15 Z762 15),(R Z4861 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2136,(R Z5757 u102 102),Z2136,Z2136⟩,⟨Z2871,Z7015,Z2871,Z2871⟩,Z3800⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5159 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2328,Z5851,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z7255 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z263,Z4572,Z263,Z263⟩,⟨Z1824,(R (R Z5310 u84 84) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2528 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R Z7751 u34 34) u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4769 u72 72) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2033,(R (R Z5395 u86 86) u124 124),Z2033,Z2033⟩,⟨(R u49 Z2717 49),(R (R Z6877 u68 68) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3689⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4888 u72 72),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2181,Z5779,Z2181,Z2181⟩,⟨(R u49 Z2921 49),Z7051,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3859⟩,⟨⟨Z1236,Z5189,Z1236,Z1236⟩,⟨Z2352,(R Z6000 u68 68),Z2352,Z2352⟩,⟨(R Z3199 u30 30),(R Z7286 u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4193 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4218 u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5198 u84 84) u86 86),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨Z2357,Z6044,Z2357,Z2357⟩,⟨Z3208,(R (R Z7322 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4588,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1835,(R Z5315 u86 86),Z1835,Z1835⟩,⟨(R u113 Z2533 113),(R Z6636 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R (R Z7757 u34 34) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2038,(R Z5402 u86 86),Z2038,Z2038⟩,⟨(R u113 Z2733 113),Z6884,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3696⟩,⟨⟨Z940,(R Z4895 u72 72),Z940,Z940⟩,⟨(R Z2187 u98 98),(R Z5786 u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2946 113),Z7081,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4280 u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1470 u30 30),(R Z5215 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2377,Z6148,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z7422,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z364,Z4622,Z364,Z364⟩,⟨Z1896,(R (R Z5333 u86 86) u90 90),Z1896,Z1896⟩,⟨(R u113 Z2569 113),(R Z6732 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7824 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4792 u72 72) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2061,(R Z5492 u124 124),Z2061,Z2061⟩,⟨Z2778,Z6930,Z2778,Z2778⟩,Z3732⟩,⟨⟨Z1046,(R Z5073 u86 86),Z1046,Z1046⟩,⟨(R Z2237 u108 108),(R Z5808 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2997,Z7173,Z2997,Z2997⟩,(R (R Z3984 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5271 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6255 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R (R Z7595 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1939,(R Z5353 u86 86),Z1939,Z1939⟩,⟨(R u113 Z2633 113),(R (R (R Z6769 u34 34) u68 68) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u15 Z734 15),(R Z4809 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2108,(R Z5573 u90 90),Z2108,Z2108⟩,⟨(R u127 Z2840 127),(R (R Z6994 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩,⟨⟨Z1095,(R (R Z5118 u91 91) u102 102),Z1095,Z1095⟩,⟨(R Z2265 u12 12),(R Z5833 u124 124),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3083,(R (R Z7217 u34 34) u98 98),Z3083,Z3083⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4464 u91 91) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1798,(R (R Z5296 u84 84) u124 124),Z1798,Z1798⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6544 u34 34) u98 98),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3393,(R (R Z7738 u34 34) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z512,Z4728,Z512,Z512⟩,⟨Z2016,(R (R Z5383 u86 86) u102 102),Z2016,Z2016⟩,⟨Z2685,(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),Z2685,Z2685⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u72 72) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,Z5764,Z2143,Z2143⟩,⟨Z2886,(R Z7029 u108 108),Z2886,Z2886⟩,Z3816⟩,⟨⟨(R u24 Z1185 24),(R Z5164 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2339,(R Z5858 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7262,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4236 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1297,(R (R Z5202 u84 84) u86 86),Z1297,Z1297⟩,⟨Z2361,Z6065,Z2361,Z2361⟩,⟨(R u94 Z3213 94),Z7331,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4596 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1843,(R Z5320 u86 86),Z1843,Z1843⟩,⟨(R u113 Z2537 113),(R Z6684 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R (R (R Z7761 u34 34) u98 98) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4779 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2042,(R Z5408 u86 86),Z2042,Z2042⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z4901 u72 72) u124 124),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2192,(R Z5790 u102 102),Z2192,Z2192⟩,⟨(R u113 Z2955 113),Z7104,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4294 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 Z1481 94),(R (R Z5220 u84 84) u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2384,Z6168,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7472,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z375,Z4634,Z375,Z375⟩,⟨(R Z1918 u102 102),(R (R (R Z5338 u86 86) u90 90) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2576 113),(R Z6747 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3553⟩,⟨⟨(R u94 Z705 94),(R (R Z4796 u72 72) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2077 u102 102),(R Z5544 u90 90),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6941 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3741⟩,⟨⟨(R Z1071 u86 86),(R Z5078 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2243,(R (R Z5812 u102 102) u124 124),Z2243,Z2243⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7183 u108 108),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,(R (R Z4000 u72 72) u91 91)⟩⟩,⟨⟨⟨Z160,Z4356,Z160,Z160⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6344,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4688 u124 124),Z459,Z459⟩,⟨Z1977,(R Z5360 u86 86),Z1977,Z1977⟩,⟨Z2647,(R Z6777 u68 68),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u79 Z748 79),(R (R Z4818 u72 72) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2115,(R Z5643 u91 91),Z2115,Z2115⟩,⟨(R u127 Z2849 127),(R (R Z6998 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨Z1142,Z5150,Z1142,Z1142⟩,⟨Z2303,(R Z5841 u124 124),Z2303,Z2303⟩,⟨(R Z3094 u28 28),Z7224,(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4490,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1809,(R Z5300 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2514 49),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R (R Z7742 u34 34) u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4753 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z2025,(R (R Z5387 u86 86) u102 102),Z2025,Z2025⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6854 u68 68),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4877 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2152,Z5770,Z2152,Z2152⟩,⟨(R Z2906 u128 128),Z7035,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3830⟩,⟨⟨(R u24 Z1192 24),Z5174,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z7273 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4248 u84 84) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5206 u84 84) u86 86) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2365,Z6096,Z2365,Z2365⟩,⟨(R u94 Z3223 94),Z7374,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4604 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5324 u86 86),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2541,(R Z6714 u68 68),Z2541,Z2541⟩,⟨Z3498,(R (R Z7765 u34 34) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z669,(R (R Z4783 u72 72) u84 84),Z669,Z669⟩,⟨Z2046,(R (R Z5413 u86 86) u124 124),Z2046,Z2046⟩,⟨Z2767,(R (R Z6907 u34 34) u98 98),Z2767,Z2767⟩,Z3716⟩,⟨⟨(R u24 Z976 24),(R Z5058 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2199,(R Z5797 u102 102),Z2199,Z2199⟩,⟨Z2965,(R (R (R Z7132 u34 34) u98 98) u108 108),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4300 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5228 u84 84) u90 90),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2393,(R (R Z6195 u34 34) u98 98),Z2393,Z2393⟩,⟨(R u63 Z3266 63),Z7488,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4652,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1923,(R (R (R Z5343 u86 86) u91 91) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2597 49),(R (R (R Z6754 u34 34) u68 68) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3569⟩,⟨⟨(R u94 Z716 94),(R (R Z4800 u72 72) u91 91),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z2081 u72 72),(R (R Z5554 u90 90) u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6961 u34 34) u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3747⟩,⟨⟨(R u24 Z1079 24),(R Z5083 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2248,Z5819,Z2248,Z2248⟩,⟨Z3018,Z7187,Z3018,Z3018⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4408 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1771,(R (R Z5282 u84 84) u102 102),Z1771,Z1771⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3353,(R Z7624 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z481 u12 12),Z4696,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z2001,(R Z5375 u86 86),Z2001,Z2001⟩,⟨Z2665,(R (R Z6813 u68 68) u108 108),Z2665,Z2665⟩,Z3645⟩,⟨⟨(R u79 Z755 79),(R (R Z4825 u72 72) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2133,(R Z5753 u102 102),Z2133,Z2133⟩,⟨Z2860,Z7002,Z2860,Z2860⟩,Z3795⟩,⟨⟨Z1171,Z5154,Z1171,Z1171⟩,⟨Z2319,(R Z5848 u124 124),Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R (R Z7250 u34 34) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4150⟩⟩,⟨⟨⟨Z256,Z4560,Z256,Z256⟩,⟨Z1817,(R Z5307 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2525 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7747 u34 34) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4764 u72 72),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z2030,(R Z5392 u86 86),Z2030,Z2030⟩,⟨(R u49 Z2705 49),(R Z6867 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3684⟩,⟨⟨Z888,(R Z4883 u72 72),Z888,Z888⟩,⟨Z2168,Z5775,Z2168,Z2168⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z7043 u34 34) u98 98),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3848⟩,⟨⟨(R u24 Z1201 24),Z5183,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2349,(R Z5980 u68 68),Z2349,Z2349⟩,⟨Z3177,(R Z7283 u108 108),Z3177,Z3177⟩,(R (R Z4190 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4260 u86 86) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u28 28),(R Z5210 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2369,(R (R Z6131 u34 34) u98 98),Z2369,Z2369⟩,⟨(R u63 Z3235 63),(R Z7391 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4612 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1873,(R (R Z5328 u86 86) u90 90),Z1873,Z1873⟩,⟨(R u49 Z2546 49),(R Z6728 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7770,Z3517,Z3517⟩⟩,⟨⟨Z693,(R (R Z4787 u72 72) u86 86),Z693,Z693⟩,⟨Z2050,(R (R Z5417 u86 86) u124 124),Z2050,Z2050⟩,⟨Z2774,Z6914,Z2774,Z2774⟩,Z3726⟩,⟨⟨(R u24 Z983 24),(R Z5069 u84 84),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2229,(R Z5802 u102 102),Z2229,Z2229⟩,⟨Z2981,Z7157,Z2981,Z2981⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4308 u86 86) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5232 u84 84) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R Z2398 u102 102),Z6212,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),(R (R Z7591 u34 34) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4664,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1932,(R (R Z5348 u86 86) u91 91),Z1932,Z1932⟩,⟨(R u113 Z2622 113),(R Z6761 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3577⟩,⟨⟨(R u15 Z727 15),(R Z4805 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2093,(R Z5566 u90 90),Z2093,Z2093⟩,⟨(R u63 Z2815 63),Z6969,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3760⟩,⟨⟨Z1086,(R Z5087 u86 86),Z1086,Z1086⟩,⟨Z2256,Z5828,Z2256,Z2256⟩,⟨(R u127 Z3056 127),(R Z7197 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4438 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1789,(R Z5289 u84 84),Z1789,Z1789⟩,⟨Z2477,(R (R Z6536 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3375,Z7632,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z496 76),Z4712,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z2007,(R Z5379 u86 86),Z2007,Z2007⟩,⟨Z2670,(R (R (R Z6839 u34 34) u68 68) u98 98),Z2670,Z2670⟩,Z3652⟩,⟨⟨(R u15 Z767 15),(R Z4863 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2137,(R Z5758 u102 102),Z2137,Z2137⟩,⟨(R u24 Z2872 24),Z7016,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3810⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z5160 u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2329,Z5853,Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R (R Z7256 u34 34) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4158⟩⟩,⟨⟨⟨Z267,Z4574,Z267,Z267⟩,⟨Z1825,(R Z5311 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2529 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7752 u34 34) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2034,(R Z5397 u86 86),Z2034,Z2034⟩,⟨(R u49 Z2719 49),(R Z6880 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4889 u72 72),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5780,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u49 Z2932 49),Z7055,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩,⟨⟨Z1241,(R (R Z5193 u84 84) u86 86),Z1241,Z1241⟩,⟨Z2353,(R Z6019 u68 68),Z2353,Z2353⟩,⟨(R Z3200 u30 30),Z7289,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4194 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4220 u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R (R Z5199 u84 84) u86 86) u102 102),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨Z2358,Z6052,Z2358,Z2358⟩,⟨(R u94 Z3210 94),Z7324,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4590 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1836,(R Z5317 u86 86),Z1836,Z1836⟩,⟨(R u113 Z2534 113),Z6668,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7758 u34 34) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4776 u72 72) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2039,(R Z5404 u86 86),Z2039,Z2039⟩,⟨(R u113 Z2738 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z4898 u72 72),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5787,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1478 94),(R Z5216 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2378,(R Z6152 u108 108),Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R (R Z7451 u34 34) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4624,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1897,(R (R Z5335 u86 86) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2571 113),(R Z6735 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3546,(R Z7845 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z702,(R (R Z4793 u72 72) u86 86),Z702,Z702⟩,⟨Z2062,Z5499,Z2062,Z2062⟩,⟨Z2779,Z6931,Z2779,Z2779⟩,Z3733⟩,⟨⟨Z1048,(R (R Z5074 u86 86) u90 90),Z1048,Z1048⟩,⟨(R Z2238 u108 108),(R (R Z5809 u102 102) u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3008,Z7175,Z3008,Z3008⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4336 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5273 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6256 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z7596 u34 34) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1940,(R (R Z5354 u86 86) u102 102),Z1940,Z1940⟩,⟨(R u113 Z2634 113),(R (R Z6774 u68 68) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩,⟨⟨(R u15 Z737 15),(R Z4810 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2109,(R Z5577 u90 90),Z2109,Z2109⟩,⟨(R u127 Z2841 127),(R (R Z6995 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩,⟨⟨Z1129,(R Z5129 u102 102),Z1129,Z1129⟩,⟨(R Z2267 u12 12),Z5834,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3085,Z7218,Z3085,Z3085⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4478 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1799,(R Z5297 u84 84),Z1799,Z1799⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z6547 u34 34) u98 98),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3395,(R (R Z7739 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z524 15),(R Z4732 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z2019,(R (R Z5384 u86 86) u102 102),Z2019,Z2019⟩,⟨(R Z2694 u124 124),(R (R (R Z6845 u34 34) u68 68) u98 98),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4872 u72 72) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2146,Z5765,Z2146,Z2146⟩,⟨Z2888,(R Z7030 u108 108),Z2888,Z2888⟩,Z3817⟩,⟨⟨(R u24 Z1186 24),Z5166,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2340,Z5859,Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z7263,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4240 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1298,(R (R Z5203 u84 84) u86 86),Z1298,Z1298⟩,⟨Z2362,Z6069,Z2362,Z2362⟩,⟨Z3220,(R (R Z7359 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4598 u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1844 u34 34),(R Z5321 u86 86),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2538 113),(R Z6688 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R (R (R Z7762 u34 34) u98 98) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4780 u72 72) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2043,(R Z5409 u86 86),Z2043,Z2043⟩,⟨(R u113 Z2745 113),Z6901,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3704⟩,⟨⟨(R u24 Z971 24),(R Z4902 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2193,(R Z5791 u102 102),Z2193,Z2193⟩,⟨(R u113 Z2956 113),Z7105,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4297 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1482 94),(R Z5221 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2386,Z6172,Z2386,Z2386⟩,⟨(R u127 Z3260 127),Z7473,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨(R Z1919 u102 102),(R (R Z5339 u86 86) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2593 u98 98),(R Z6748 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3563⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4797 u72 72) u86 86) u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5550 u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R Z2801 u86 86),Z6943,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3742⟩,⟨⟨(R Z1072 u86 86),(R (R Z5079 u86 86) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2244,(R Z5813 u102 102),Z2244,Z2244⟩,⟨(R (R Z3015 u90 90) u124 124),Z7184,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4364 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5278 u84 84) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6409 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3345,Z7617,Z3345,Z3345⟩⟩,⟨⟨Z465,Z4692,Z465,Z465⟩,⟨Z1984,(R (R Z5361 u86 86) u124 124),Z1984,Z1984⟩,⟨Z2652,(R Z6778 u68 68),Z2652,Z2652⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R (R Z4819 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2121,(R Z5675 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2850 127),(R (R Z6999 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨Z1155,Z5151,Z1155,Z1155⟩,⟨Z2304,Z5843,Z2304,Z2304⟩,⟨(R Z3095 u28 28),Z7225,(R Z3095 u28 28),(R Z3095 u28 28)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4492,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1812,(R (R Z5301 u84 84) u124 124),Z1812,Z1812⟩,⟨(R u49 Z2515 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R (R (R Z7743 u34 34) u98 98) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4758 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z2027,(R (R (R Z5388 u86 86) u102 102) u124 124),Z2027,Z2027⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6855 u68 68),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3680⟩,⟨⟨Z864,(R Z4879 u72 72),Z864,Z864⟩,⟨Z2155,(R Z5772 u124 124),Z2155,Z2155⟩,⟨(R (R Z2907 u88 88) u128 128),Z7036,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3841⟩,⟨⟨(R u24 Z1194 24),Z5177,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2345,(R Z5872 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z7275,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4252 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5207 u84 84) u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2366,Z6104,Z2366,Z2366⟩,⟨(R Z3224 u128 128),Z7380,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4606 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z5325 u86 86) u124 124),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u49 Z2542 49),(R Z6716 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R (R Z7766 u34 34) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z671,(R (R Z4784 u72 72) u86 86),Z671,Z671⟩,⟨Z2047,(R Z5414 u86 86),Z2047,Z2047⟩,⟨Z2768,Z6910,Z2768,Z2768⟩,Z3719⟩,⟨⟨(R u24 Z977 24),(R (R Z5059 u84 84) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2204,(R Z5798 u102 102),Z2204,Z2204⟩,⟨Z2977,(R (R Z7135 u34 34) u98 98),Z2977,Z2977⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4302 u86 86),Z88,Z88⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5229 u84 84) u90 90),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2395 u102 102),(R (R Z6196 u34 34) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3267 63),(R (R Z7588 u34 34) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4656,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1926,(R (R Z5344 u86 86) u91 91),Z1926,Z1926⟩,⟨(R u49 Z2598 49),(R Z6757 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨(R u94 Z717 94),(R Z4801 u72 72),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5555 u90 90) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6966 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u24 Z1080 24),(R Z5084 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2250,Z5822,Z2250,Z2250⟩,⟨(R u63 Z3024 63),Z7189,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4412 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1786,(R (R (R Z5283 u84 84) u102 102) u124 124),Z1786,Z1786⟩,⟨Z2466,Z6428,Z2466,Z2466⟩,⟨Z3357,(R Z7626 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z483 u12 12),Z4700,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z2002,(R Z5376 u86 86),Z2002,Z2002⟩,⟨Z2666,(R Z6814 u68 68),Z2666,Z2666⟩,Z3647⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z4859 u72 72) u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2134,(R Z5754 u102 102),Z2134,Z2134⟩,⟨(R u24 Z2863 24),Z7003,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3797⟩,⟨⟨Z1174,(R Z5157 u102 102),Z1174,Z1174⟩,⟨Z2326,Z5849,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4152⟩⟩,⟨⟨⟨Z261,Z4564,Z261,Z261⟩,⟨Z1818,(R (R Z5308 u84 84) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2526 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R (R Z7749 u34 34) u98 98) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R Z4765 u72 72),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z2031,(R Z5393 u86 86),Z2031,Z2031⟩,⟨(R u49 Z2706 49),(R (R Z6875 u68 68) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨Z889,(R Z4886 u72 72),Z889,Z889⟩,⟨Z2169,Z5776,Z2169,Z2169⟩,⟨Z2912,(R Z7048 u108 108),Z2912,Z2912⟩,Z3854⟩,⟨⟨(R (R u24 Z1204 24) u32 32),Z5184,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2350,(R (R (R Z5991 u34 34) u68 68) u98 98),Z2350,Z2350⟩,⟨Z3182,(R Z7284 u108 108),Z3182,Z3182⟩,(R (R Z4191 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4274 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1366 u28 28),(R Z5212 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2370,(R (R Z6132 u34 34) u98 98),Z2370,Z2370⟩,⟨(R u63 Z3237 63),Z7396,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4616 u102 102) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1892,(R (R Z5330 u86 86) u90 90),Z1892,Z1892⟩,⟨(R u49 Z2548 49),(R Z6729 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,Z7774,Z3519,Z3519⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4789 u72 72) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2051,(R Z5424 u90 90),Z2051,Z2051⟩,⟨Z2775,Z6915,Z2775,Z2775⟩,Z3727⟩,⟨⟨Z986,(R Z5070 u84 84),Z986,Z986⟩,⟨Z2230,(R Z5803 u102 102),Z2230,Z2230⟩,⟨Z2983,(R Z7166 u108 108),Z2983,Z2983⟩,Z3886⟩⟩,⟨⟨⟨Z113,(R Z4312 u86 86),Z113,Z113⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5233 u84 84) u90 90) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),(R Z6216 u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3317,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R Z4668 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1933,(R (R Z5349 u86 86) u91 91),Z1933,Z1933⟩,⟨(R u113 Z2623 113),(R Z6762 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨(R u15 Z730 15),(R Z4806 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2104,(R Z5568 u90 90),Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z6970,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨(R u24 Z1088 24),(R Z5093 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2259,Z5829,Z2259,Z2259⟩,⟨(R u127 Z3061 127),Z7199,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4442 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1791,(R Z5291 u84 84),Z1791,Z1791⟩,⟨Z2478,(R (R Z6539 u34 34) u98 98),Z2478,Z2478⟩,⟨Z3378,(R (R Z7733 u34 34) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z498 76),(R Z4716 u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z2009,(R (R Z5380 u86 86) u124 124),Z2009,Z2009⟩,⟨Z2671,(R (R (R Z6840 u34 34) u68 68) u98 98),Z2671,Z2671⟩,Z3658⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4864 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2139,(R Z5760 u102 102),Z2139,Z2139⟩,⟨(R u24 Z2875 24),(R Z7017 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3811⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z5161 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2330,Z5854,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z7257,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4160⟩⟩,⟨⟨⟨Z268,Z4576,Z268,Z268⟩,⟨Z1826,(R (R Z5312 u84 84) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7753 u34 34) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4771 u72 72) u84 84) u91 91),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2035,(R Z5399 u86 86),Z2035,Z2035⟩,⟨(R u113 Z2727 113),(R Z6881 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3691⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4890 u72 72),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5781 u124 124),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2935,Z7065,Z2935,Z2935⟩,Z3861⟩,⟨⟨Z1242,(R (R (R Z5194 u84 84) u86 86) u90 90),Z1242,Z1242⟩,⟨Z2354,(R Z6028 u68 68),Z2354,Z2354⟩,⟨(R Z3201 u30 30),Z7290,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4195 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22523 ok22523)
