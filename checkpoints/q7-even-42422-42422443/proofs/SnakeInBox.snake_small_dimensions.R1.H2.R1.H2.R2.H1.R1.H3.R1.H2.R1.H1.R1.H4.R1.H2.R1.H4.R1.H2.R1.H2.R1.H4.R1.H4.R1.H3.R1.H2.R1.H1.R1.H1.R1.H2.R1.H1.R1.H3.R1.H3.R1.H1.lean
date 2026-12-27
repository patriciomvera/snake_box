import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084306408210998558736) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 8855364992568851546158) (lf 1368227) (lf 1368227)) (node (lf 59928820162635) (lf 936825695286984716) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175169744) (lf 9002902918560800620594) (lf 16175169744) (lf 16175169744))) (node (node (lf 92368641532036) (lf 14362001432) (lf 92368641532036) (lf 92368641532036)) (node (lf 11745443982) (lf 8855446081551400173658) (lf 11745443982) (lf 11745443982)) (node (lf 8929188018558074372242) (lf 8117450179329202356244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664395965) (lf 8707800054874742849596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 936836693155233928) (lf 1080949679992504348) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772813337) (lf 765686710423339016) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 936852081955274788) (lf 1794139) (lf 1794139)) (lf 3162419)) (node (node (lf 14698111115) (lf 9150593959243499175976) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 666609713886167052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 882806686598234160) (lf 1990819) (lf 1990819)) (lf 3342709))) (node (node (node (lf 1335435) (lf 8855220860888101011472) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 1080987063388209204) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625468941) (lf 1062930883167944724) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329169461) (lf 1098976173398753330) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 1116992771199516696) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 108858631249990) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433429) (lf 9003001981259928535060) (lf 7852433429) (lf 7852433429)) (node (lf 1843393) (lf 8707800059272789360708) (lf 1843393) (lf 1843393))) (node (node (lf 14161240211) (lf 95668786282536) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 7453286321284087955464) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 1062963868517138468) (lf 68725987057749) (lf 68725987057749)) (lf 3440961)) (node (node (lf 103914386186381) (lf 12885426228) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377182341) (lf 76972793561100) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 891820483057057840) (lf 1892455) (lf 1892455)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 8265096187314162008080) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 1117005965339246668) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 990873288056373268) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 7748524324844804292664) (lf 7986798679) (lf 7986798679))) (node (node (lf 1171471) (lf 1117005965339246616) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 6124985639985762959368) (lf 33538661834773) (lf 33538661834773)) (node (lf 990909030104334484) (lf 891806189405683748) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 1062958370959196230) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 864783491727261736) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 7305757404690416893960) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008927827197329564) (lf 828753597881057318) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3277139)) (node (node (lf 270363) (lf 113262583201856) (lf 270363) (lf 270363)) (node (lf 1035945575395639430) (lf 1062926485121531916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 111057654333488) (lf 7181262891) (lf 7181262891)) (lf 1116985077504344104))) (node (node (node (lf 13355901063) (lf 92362466721816) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 9150548944137946316878) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329751184) (lf 7674674278363839266836) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727329366109) (lf 1062950674377801784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26939175854089) (lf 9150341751067296202780) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 801715503818375176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794711) (lf 909824986230177828) (lf 794711) (lf 794711)) (node (lf 3195173) (lf 8707854109065387671632) (lf 3195173) (lf 3195173))) (node (node (lf 1677910037) (lf 1080956277062467624) (lf 1677910037) (lf 1677910037)) (node (lf 68723839311925) (lf 891787499989942280) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 9002812842170206535722) (lf 942183) (lf 942183)) (lf 3178861)) (node (node (lf 6509830173) (lf 123159664394326) (lf 6509830173) (lf 6509830173)) (node (lf 7046995977) (lf 7453331359479384997900) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 6936804531906789441586) (lf 7584211023) (lf 7584211023)) (lf 95668450787374)))) (node (node (node (node (lf 90119) (lf 8855193839290336739344) (lf 90119) (lf 90119)) (node (lf 10773348927599102173218) (lf 1080966172666970164) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 42336231399437) (lf 990868890815528972) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 909824988243640370) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 16643981336) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 666607515869544456) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241820755) (lf 891794097059708948) (lf 6241820755) (lf 6241820755)) (node (lf 1007727) (lf 8707854098070271393852) (lf 1007727) (lf 1007727))) (node (node (lf 1812111379) (lf 954848888547278876) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023607) (lf 828737101985349640) (lf 66524816023607) (lf 66524816023607)) (node (lf 120960977617050) (lf 1098981670956531748) (lf 120960977617050) (lf 120960977617050)) (lf 3359031)) (node (node (lf 15944730714125) (lf 9298275998224501112872) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 7231790286609372577804) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 945857082320945200) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 872488965) (lf 1080943082922737680) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 927847081589702720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 6936723450620822208532) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676543674628493180980) (lf 8117414170323392626744) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797105876965343236) (lf 1008911876090232856) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 6567671468958578475016) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 765703198936973348) (lf 64327135043605) (lf 64327135043605)) (node (lf 3195139) (lf 9002956971651933814852) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 11274911784) (lf 29139004497941) (lf 29139004497941)) (node (lf 136901614297257) (lf 8707664918298619166728) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 1098999263142838308) (lf 68725987057693) (lf 68725987057693)) (lf 3547567)) (node (node (lf 103914654638221) (lf 14362001460) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276495052932) (lf 9002758782482003574796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 107759119401008) (lf 6912794663) (lf 6912794663)) (lf 10939924496))) (node (node (node (lf 1105927) (lf 8265123208911926280208) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 1135023662652096588) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965261) (lf 6936777493816350752788) (lf 7583965261) (lf 7583965261)) (node (lf 8121131113) (lf 7674755362948341383224) (lf 8121131113) (lf 8121131113))) (node (node (lf 5301985295) (lf 1117009263874179096) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 6789068426640514777096) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 107756703318052) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 8707800062571324244042) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 819747496258879528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366643826858) (lf 8117414143935113560072) (lf 103366643826858) (lf 103366643826858)) (node (lf 794719) (lf 936839988938145830) (lf 794719) (lf 794719)) (lf 3539291)) (node (node (lf 778263) (lf 136352327729216) (lf 778263) (lf 778263)) (node (lf 4765294601) (lf 8707664920497642422284) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 990906273405468720) (lf 1941613) (lf 1941613)) (lf 12483584058))) (node (node (node (lf 1677795335) (lf 927833887449874456) (lf 1677795335) (lf 1677795335)) (node (lf 1053937981793255562) (lf 9298167932724164952142) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131956429430928) (lf 8707691946493453205524) (lf 131956429430928) (lf 131956429430928)) (node (lf 14020088513050675347548) (lf 7453367414664683094076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 82209907429036952849072140) (lf 102265050841116) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 891787497707962376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712729) (lf 97863514603556) (lf 712729) (lf 712729)) (node (lf 3326245) (lf 9003074071839315427408) (lf 3326245) (lf 3326245))) (node (node (lf 84626873552489231146975240) (lf 8855364989270316662824) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 9002920909869565952008) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 936842187961401386) (lf 1925349) (lf 1925349)) (lf 3375473)) (node (node (lf 4362346513) (lf 136354475212896) (lf 4362346513) (lf 4362346513)) (node (lf 860169) (lf 7453367388276404027404) (lf 860169) (lf 860169)) (node (lf 1974385) (lf 846774593460338738) (lf 1974385) (lf 1974385)) (lf 116553870311459)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 119852807847988) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 81367081975828) (lf 59928820162629) (lf 59928820162629)) (node (lf 111830139851395719213236274) (lf 936846586007912498) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476770955) (lf 105557411659800) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 1098953083654234120) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045651) (lf 8117504222524730900500) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072817) (lf 9003074060844199149628) (lf 2072817) (lf 2072817))) (node (node (lf 5570453523) (lf 8265096193911231774748) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 909801896485978120) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555817037) (lf 909835981346619428) (lf 53332555817037) (lf 53332555817037)) (lf 3359035)) (node (node (lf 51131384569877) (lf 113261375242286) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 747674506507878412) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1098979471933243440) (lf 7315693605) (lf 7315693605)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 9150449830861283524624) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8855365002464456196160) (lf 26940786663461) (lf 26940786663461)) (node (lf 114363102445710) (lf 801722100888240148) (lf 114363102445710) (lf 114363102445710)) (node (lf 1135043461982863588) (lf 7305793459875714990136) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321394720907) (lf 116553870311448) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089971177395601554) (lf 7305541231908302716936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 882796790993436708) (lf 134704470319301) (lf 134704470319301)) (node (lf 3318163) (lf 1062957271447568452) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136351858475176) (lf 7305739390291907379208) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718491165) (lf 828753594659766310) (lf 68725718491165) (lf 68725718491165)) (lf 3342661)) (node (node (lf 121508719730837) (lf 16643981364) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839052807) (lf 846753699786522636) (lf 5839052807) (lf 5839052807)) (node (lf 7584161833) (lf 945864778902454320) (lf 7584161833) (lf 7584161833)) (lf 117660831105048))) (node (node (node (lf 79187223900077411688054791) (lf 9150666003643397701648) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57728186064937) (lf 1135026961187029068) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843418129) (lf 7674647256766074994708) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712114361) (lf 9002920936257845018680) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892722831) (lf 1080987063388209176) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 7453151213295266594824) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 120952453464100) (lf 118211594469526) (lf 118211594469526)) (node (lf 3424537) (lf 8707854105766852788298) (lf 3424537) (lf 3424537))) (node (node (lf 3691192343) (lf 864783492532666408) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 7305793433487435923464) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 1062940778773151782) (lf 6510321745) (lf 6510321745)) (lf 3514795)) (node (node (lf 1319055) (lf 14362001484) (lf 1319055) (lf 1319055)) (node (lf 860231) (lf 7453313345080875483148) (lf 860231) (lf 860231)) (node (lf 13429788193594314408012) (lf 115455700910128) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 14362632278))) (node (node (node (lf 79790579942186610048679940) (lf 11677319192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189349415) (lf 9150548947436481200212) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 7453331363877431509012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020088509751603462204) (lf 7674737350748855124028) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88520417976457) (lf 123155772080156) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 74773770305544) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510256153) (lf 882806686598234148) (lf 6510256153) (lf 6510256153)) (node (lf 3162411) (lf 9003074072938827055186) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 8265105207707556298792) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 945830695518486536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 846774590507466800) (lf 1925351) (lf 1925351)) (lf 3506545)) (node (node (lf 12953329821) (lf 138555109113976) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 8707745985290935238668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722695729) (lf 7453367409167124955186) (lf 62129722695729) (lf 62129722695729)) (lf 9663873040)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 963886874261880884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 882786895388770324) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 9002956961756329164850) (lf 2007157) (lf 2007157))) (node (node (lf 11476885643) (lf 123151745187864) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132681310224) (lf 103360468844592) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7852499029) (lf 945837292588253204) (lf 7852499029) (lf 7852499029)) (node (lf 2040033) (lf 8117477227315245695044) (lf 2040033) (lf 2040033))) (node (node (lf 14161191059) (lf 8265123215508996046876) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 1062924286098276360) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 111057654333476) (lf 68725718605901) (lf 68725718605901)) (lf 3522875)) (node (node (lf 85837127663781805736230924) (lf 136351119769646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 828739301008506892) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 990895278289027120) (lf 16443613413) (lf 16443613413)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 7822347307946563190800) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 9150666030031676768320) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412365) (lf 891794094777827348) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135043461982748884) (lf 882806689014251576) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79174300680324) (lf 136347495530520) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579237) (lf 630578721601978376) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1062940778772611108) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424519) (lf 8707800060372300988486) (lf 3424519) (lf 3424519))) (node (node (lf 83418980840616371454885892) (lf 8264925063722461151272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 828737105206640648) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733455517) (lf 91266444820518) (lf 121510733455517) (lf 121510733455517)) (lf 3293515)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 936825693676109836) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 1098987168514752560) (lf 7449976939) (lf 7449976939)) (lf 136352529055768))) (node (node (node (lf 13355786375) (lf 963856087935844376) (lf 13355786375) (lf 13355786375)) (node (lf 12349415590) (lf 1117024657037197388) (lf 12349415590) (lf 12349415590)) (node (lf 62128917192721) (lf 6936804515414115024916) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389615675) (lf 945857083797553208) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706439) (lf 7895963154052764991516) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299813) (lf 9002677715489687502856) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510272597) (lf 828760191729549348) (lf 6510272597) (lf 6510272597)) (node (lf 3440927) (lf 8117513262709334491216) (lf 3440927) (lf 3440927))) (node (node (lf 12282159239) (lf 9150449844055423057960) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 8707745983091911983112) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709823778976) (lf 846770192460939306) (lf 123709823778976) (lf 123709823778976)) (lf 3309923)) (node (node (lf 87971266216078) (lf 117661971955796) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047094341) (lf 828739304229896204) (lf 7047094341) (lf 7047094341)) (node (lf 131957302051044) (lf 1098999263142838320) (lf 131957302051044) (lf 131957302051044)) (lf 16107462768))) (node (node (node (lf 79174032212100) (lf 12885426200) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943849737030778894) (lf 9150666041026793046100) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 118211795902611) (lf 8707709960891962720276) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980484285) (lf 8707773033276978577468) (lf 16980484285) (lf 16980484285))) (node (node (lf 720655664502898824) (lf 864776894657495068) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101167352135830) (lf 7674593206973476683784) (lf 101167352135830) (lf 101167352135830)) (node (lf 991329) (lf 101162049536036) (lf 991329) (lf 991329)) (node (lf 3359023) (lf 1099008059235991656) (lf 3359023) (lf 3359023))) (node (node (lf 14698127515) (lf 8265123222106065813544) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1062924286098735112) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 990889780730806320) (lf 1990891) (lf 1990891)) (lf 3195253)) (node (node (lf 303139) (lf 8265006131814288850990) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 7674755338759085572108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577312605488510795824) (lf 9002893911361545863218) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1080943082922508304))))) (node (node (node (node (node (lf 90117) (lf 756683907336044560) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 8855401021365870575662) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 8707800028486463782924) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 7674755359649806499890) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 14630469656) (lf 1138699) (lf 1138699)) (node (lf 11745411214) (lf 9298167939321234718810) (lf 11745411214) (lf 11745411214)) (node (lf 8929206032956583854226) (lf 882786897804951572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104127525053) (lf 9002947960054632546364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 936836693155217544) (lf 8855274910680699322396) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136309) (lf 8707628889501600137224) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 990895278289027108) (lf 51133398278219) (lf 51133398278219)) (lf 3277107)) (node (node (lf 14698373275) (lf 9298167911833444024360) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779502624) (lf 6567707499954620760076) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8929278100447367282850) (lf 891813885987192880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619))) (node (node (node (lf 1335443) (lf 9150368766067990708240) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 864791189114060854) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 1098959680723779604) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 9003074055346641010738) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42333143932939) (lf 105558217064472) (lf 42333143932939) (lf 42333143932939)) (node (lf 92484965266054652776169490) (lf 5460866824533992112136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045637) (lf 1062930883168501780) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461647171776) (lf 9002947964452679057476) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 14161436819) (lf 11274715176) (lf 14161436819) (lf 14161436819)) (node (lf 66524279021593) (lf 7748434226463977652232) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 1098992666072973348) (lf 53332555767837) (lf 53332555767837)) (lf 3473729)) (node (node (lf 121506572230797) (lf 622644) (lf 121506572230797) (lf 121506572230797)) (node (lf 125358554259650) (lf 1062926485121433612) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047274567) (lf 909834881834975280) (lf 7047274567) (lf 7047274567)) (lf 3473791))) (node (node (node (lf 10000375941) (lf 8855391997673941401616) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 1008922871206674508) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412305) (lf 81370840170516) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 891813888269008952) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 963886874261880856) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299827) (lf 6272559592575707807752) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653364884) (lf 97859890708516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293453) (lf 1098987168515031110) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 1008898681950601256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 7453331357280361742344) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 9002857875967457067046) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3293523)) (node (node (lf 270359) (lf 116561118134336) (lf 270359) (lf 270359)) (node (lf 5436399685) (lf 1098955282677366796) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 1062960569982206000) (lf 15906726091) (lf 15906726091)) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 819747494782369816) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 8265123242996786741326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131955422773392) (lf 7748461254658811691028) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727329366077) (lf 1098979471933636664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26939175837705) (lf 9297915703657241051164) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 828737101985251336) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 936846584397053988) (lf 8120967255) (lf 8120967255)) (node (lf 3227941) (lf 9003002014245277368400) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 1116985074618302504) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 8707754990291166740488) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 9002857878166480322602) (lf 942187) (lf 942187)) (lf 3244397)) (node (node (lf 2214797329) (lf 136353804124246) (lf 2214797329) (lf 2214797329)) (node (lf 860241) (lf 7674692288364302270476) (lf 860241) (lf 860241)) (node (lf 7584210991) (lf 9002839868166017318962) (lf 7584210991) (lf 7584210991)) (lf 100066497314868)))) (node (node (node (node (lf 155655) (lf 9150341744470226436112) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 954868679756480564) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 8707854071681992327180) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 9002920932959310135346) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 16912449560) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622097) (lf 666607518017028104) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933445) (lf 9002902902068126203924) (lf 5704933445) (lf 5704933445)) (node (lf 974959) (lf 9003002003250161090620) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 981870486714155036) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 846751500763267080) (lf 31339772715033) (lf 31339772715033)) (node (lf 120960977551514) (lf 107759119400996) (lf 120960977551514) (lf 120960977551514)) (lf 3408183)) (node (node (lf 18143888187405) (lf 11677368366) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115490054304) (lf 666609717644263436) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047258149) (lf 990893079265738800) (lf 7047258149) (lf 7047258149)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 7896071233846752313360) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 1080969471202000960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858267791) (lf 747678908983590932) (lf 114912858267791) (lf 114912858267791)) (node (lf 112434676557187076642734132) (lf 846777891995222072) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9887797112474236461066) (lf 1080969471201902616) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133603213631667) (lf 6789032397843495747592) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 91262686642212) (lf 121510330785989) (lf 121510330785989)) (node (lf 3219847) (lf 990899677141106756) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 113260972589096) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184553) (lf 9002812823478508863496) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718556749) (lf 129749620686884) (lf 68725718556749) (lf 68725718556749)) (lf 3178821)) (node (node (lf 121506840682637) (lf 14630469684) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 765688909446594572) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1062957271447273520) (lf 15503777959) (lf 15503777959)) (lf 1335320))) (node (node (node (lf 2617319431) (lf 9298140877041540218896) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 1008923970718318668) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436448785) (lf 7231925398996240449556) (lf 5436448785) (lf 5436448785)) (node (lf 8121131065) (lf 7748542339243313807416) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731956875) (lf 1008923970718318616) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286629) (lf 6936642379230459625480) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151175) (lf 108856349163556) (lf 5839151175) (lf 5839151175)) (node (lf 3277077) (lf 9002947967751213940810) (lf 3277077) (lf 3277077))) (node (node (lf 116558702747780) (lf 7600878305864728363048) (lf 116558702747780) (lf 116558702747780)) (node (lf 103366643826842) (lf 846751503716155400) (lf 103366643826842) (lf 103366643826842)) (node (lf 778331) (lf 8707800042780114944038) (lf 778331) (lf 778331)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 138551351017536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 663623) (lf 9002812825677532119052) (lf 663623) (lf 663623)) (node (lf 68727060930637) (lf 114356189265968) (lf 68727060930637) (lf 68727060930637)) (lf 12886237248))) (node (node (node (lf 1677860873) (lf 1080956277062172696) (lf 1677860873) (lf 1677860873)) (node (lf 1053944578863022218) (lf 9150666037728258162766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 9002839851673342902292) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347516) (lf 7674728343549600366652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 79724190736521) (lf 105563585773596) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 909801896485879816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885273) (lf 1062947375842476068) (lf 8120885273) (lf 8120885273)) (node (lf 3162407) (lf 990907373722501202) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 9150512894450206359592) (lf 3959660571) (lf 3959660571)) (node (lf 105565801365660) (lf 936823496263729160) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 9002947950159027896362) (lf 1990885) (lf 1990885)) (lf 3408241)) (node (node (lf 6509830161) (lf 138553498501216) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 7674728317161321299980) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 8707709977384637136946) (lf 62129856946281) (lf 62129856946281)) (lf 117653516156963)))) (node (node (node (node (lf 1138821) (lf 123154966773776) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 123151745384500) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 801722100888141844) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662547) (lf 8707800049377184710706) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 5100699672) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 1098953083654496264) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 936830093333495828) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072801) (lf 7674737355146901635140) (lf 2072801) (lf 2072801))) (node (node (lf 10134659219) (lf 8855392004271011168284) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 936823494652854280) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057755) (lf 108858631045156) (lf 68725987057755) (lf 68725987057755)) (lf 3391803)) (node (node (lf 51131384569869) (lf 116559910174766) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 765688905285795852) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 882808885621522480) (lf 7852564549) (lf 7852564549)) (lf 3391869))) (node (node (node (lf 2483134469) (lf 927820693310636048) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 8265105220901695832128) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813011087502) (lf 828743699055116308) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982863572) (lf 7453367412465659838520) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86321394720901) (lf 117653516156952) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 7453115184498247565320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 891803990382395428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 1098986069003403332) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 136350717116456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116998273120780456) (lf 7453313342881852227592) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709890978005) (lf 846767993437683750) (lf 123709890978005) (lf 123709890978005)) (lf 3162439)) (node (node (lf 121508719730829) (lf 16912449588) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630151012359) (lf 882782497342357516) (lf 56630151012359) (lf 56630151012359)) (node (lf 8121032745) (lf 990900775847247920) (lf 8121032745) (lf 8121032745)) (lf 123156241842200))) (node (node (node (lf 9597689991) (lf 9298239956233342550032) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 1080987063388209228) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 801722104512135188) (lf 7584096337) (lf 7584096337)) (node (lf 16712106168) (lf 936849884542795832) (lf 16712106168) (lf 16712106168))) (node (node (lf 11745222795) (lf 1117015860944044056) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 8117233999950018412552) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430126230) (lf 6979715108) (lf 14430126230) (lf 14430126230)) (node (lf 3490077) (lf 1062960569982451786) (lf 3490077) (lf 3490077))) (node (node (lf 5838659591) (lf 7600923341861002149928) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 7674728314962298044424) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600452128) (lf 1098969576328986662) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162467)) (node (node (lf 1269911) (lf 15033172044) (lf 1269911) (lf 1269911)) (node (lf 581641) (lf 7674674273965792755724) (lf 581641) (lf 581641)) (node (lf 13429788191944845590604) (lf 1098993765584617520) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 14362894422))) (node (node (node (lf 92918464454791) (lf 426008) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060967) (lf 8855446078252865290324) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438020455122562727954) (lf 7674692292762348781588) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549869) (lf 8117459208518689669180) (lf 16980549869) (lf 16980549869))) (node (node (lf 114908697043081) (lf 131951865233436) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 1062924286098178056) (lf 101717107859607) (lf 101717107859607)) (node (lf 991317) (lf 891813885987192868) (lf 991317) (lf 991317)) (node (lf 3244331) (lf 1062970465587101788) (lf 3244331) (lf 3244331))) (node (node (lf 10537361555) (lf 8855401018067335692328) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550108) (lf 990866691792273416) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990887) (lf 882803388063301680) (lf 1990887) (lf 1990887)) (lf 3539313)) (node (node (lf 15100813469) (lf 864786791067549742) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 9002893890470824935436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722499121) (lf 7674728338052042227762) (lf 62129722499121) (lf 62129722499121)) (lf 783705503086870544)))) (node (node (node (node (lf 1204359) (lf 7084333429808762830864) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1008922871206674484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468997) (lf 891794094777729044) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867123) (lf 990889781536456754) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624369291) (lf 131948911951896) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 1098976173398417458) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241820693) (lf 9002956945263654748180) (lf 6241820693) (lf 6241820693)) (node (lf 2040001) (lf 909834883848290372) (lf 2040001) (lf 2040001))) (node (node (lf 12013723795) (lf 9298140883638609985564) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 1098953083654111240) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 945870276460675108) (lf 51133398229021) (lf 51133398229021)) (lf 3350935)) (node (node (lf 86322065875085) (lf 138550143057966) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 846753699786424332) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 103361072824368) (lf 15906676933) (lf 15906676933)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 8265069165716397735952) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 9298239982621621616704) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 909808493555744788) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147507) (lf 8707746009480191049784) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771571798154) (lf 963883575726948376) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638579221) (lf 8707493781512778776584) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206549) (lf 801734195516096548) (lf 134705007206549) (lf 134705007206549)) (node (lf 3457287) (lf 9002947965552190685254) (lf 3457287) (lf 3457287))) (node (node (lf 83418980840616371656237060) (lf 8855220874082240544808) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 67623924949035) (lf 8707691939896383438856) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 6936777503711955402790) (lf 139103053766813) (lf 139103053766813)) (lf 3490127)) (node (node (lf 8117414157133615939724) (lf 105565599039546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035945575865442498) (lf 945832893065068556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255283307) (lf 936859778536783920) (lf 8255283307) (lf 8255283307)) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 1008892084880637976) (lf 11208351879) (lf 11208351879)) (node (lf 11342758024) (lf 8265096221399022469198) (lf 11342758024) (lf 11342758024)) (node (lf 123709085573265) (lf 7231952420594004721684) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255135803) (lf 8707809059874974351416) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 8043537106642709839900) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 747672307484622856) (lf 64325524299797) (lf 64325524299797)) (node (lf 712789) (lf 846774590507466788) (lf 712789) (lf 712789)) (node (lf 3490079) (lf 945870277937086544) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 9298023796645367906344) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 9002893888271801679880) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 882798990016774186) (lf 876645) (lf 876645)) (lf 3342691)) (node (node (lf 2214830105) (lf 123159530176596) (lf 2214830105) (lf 2214830105)) (node (lf 5436383241) (lf 8707691942095406694412) (lf 5436383241) (lf 5436383241)) (node (lf 138554573168874) (lf 129749620686896) (lf 138554573168874) (lf 138554573168874)) (lf 16644333688))) (node (node (node (lf 756683911430455428) (lf 622616) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 8855446079352376918102) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 9002857866071852417044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980353213) (lf 7748569363040101335100) (lf 16980353213) (lf 16980353213))) (node (node (lf 7674566190327676371080) (lf 85767007666204) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101167352037526) (lf 747672311913824264) (lf 101167352037526) (lf 101167352037526)) (node (lf 794649) (lf 1062950674377408548) (lf 794649) (lf 794649)) (lf 3457327)) (node (node (lf 12550627475) (lf 9150566937645734903848) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1098953083654569992) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 97863514603568) (lf 1925315) (lf 1925315)) (lf 3228021)) (node (node (lf 319523) (lf 8855301942174068244526) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 8117477196528920117260) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488242360368) (lf 7748524321546269409330) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 92368640737296))))) (node (node (node (node (node (lf 155653) (lf 7600815242275805528080) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 8855446057362144362542) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 9002947933666353479692) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986913395) (lf 7748542335944778924082) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 15033171992) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622121) (lf 9150666047623862812768) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056095482002) (lf 8707745989688981749780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1139544861982818492) (lf 945859282820808764) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1204243) (lf 7822284264148849655836) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9002776794681489833992) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 103361072824356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326259)) (node (node (lf 8043618171440365453450) (lf 9150666016837537234984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238511067168) (lf 6789068428839538032652) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1876069) (lf 909828284765110320) (lf 1876069) (lf 1876069)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 954842291477315600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 747678905225494548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582258228) (lf 7231970454783723536440) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 42333143965709) (lf 954868679756480536) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 630578717038575624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 1098959680724336660) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162371) (lf 8117513256112264724548) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 8117369107938839773192) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057741) (lf 115455700910116) (lf 68725987057741) (lf 68725987057741)) (lf 3506497)) (node (node (lf 88521223348365) (lf 13825065012) (lf 88521223348365) (lf 88521223348365)) (node (lf 116561454579844) (lf 1098955282677268492) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274535) (lf 936856480001851440) (lf 7047274535) (lf 7047274535)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 9298113855443775946768) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1080980466318344268) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 1062930883168043028) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147509) (lf 8707755016679445807160) (lf 8121147509) (lf 8121147509))) (node (node (lf 5301723147) (lf 1008922871206674456) (lf 5301723147) (lf 5301723147)) (node (lf 29140480991253) (lf 666607514862911496) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 101158828245028) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326221) (lf 9003074066341757288518) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747794) (lf 1080956277062271016) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 7674692286165279014920) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 882796793409601574) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3342675)) (node (node (lf 221207) (lf 123158187999296) (lf 221207) (lf 221207)) (node (lf 581701) (lf 6936777489418304241676) (lf 581701) (lf 581701)) (node (lf 15906726059) (lf 1098989367538040880) (lf 15906726059) (lf 15906726059)) (lf 1335348))) (node (node (node (lf 7305658333200028598407) (lf 864783491727163416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 8855446074954330406990) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898670224) (lf 8117396136133673811988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727329235005) (lf 9003074058645175894072) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44531361882121) (lf 95667980976156) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 846751500763168776) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 945853783786012708) (lf 6510272537) (lf 6510272537)) (node (lf 3260709) (lf 1062963868517335120) (lf 3260709) (lf 3260709))) (node (node (lf 1677893641) (lf 1134999473396219944) (lf 1677893641) (lf 1677893641)) (node (lf 68723570810909) (lf 9002902895471056437256) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 882798992432857130) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342701)) (node (node (lf 4362346521) (lf 131956025983066) (lf 4362346521) (lf 4362346521)) (node (lf 663561) (lf 846753702739410956) (lf 663561) (lf 663561)) (node (lf 7449927727) (lf 7674692309255023198258) (lf 7449927727) (lf 7449927727)) (lf 105564055535668)))) (node (node (node (node (lf 155659) (lf 95667175669776) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 1008911876090232884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 1098955282677825548) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332435) (lf 7748569357542543196210) (lf 8255332435) (lf 8255332435))) (node (node (lf 9597722763) (lf 864786790262095896) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 74773770526728) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433491) (lf 909808495569223700) (lf 7852433491) (lf 7852433491)) (node (lf 14093861976347205419070) (lf 1062952873401057340) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 5570207763) (lf 1008892084881031196) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 882780298319101960) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410617757850) (lf 1062957271447273508) (lf 120410617757850) (lf 120410617757850)) (lf 3424567)) (node (node (lf 33537050976269) (lf 105564793733166) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 8707529812508821061644) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 101162049536048) (lf 7852630117) (lf 7852630117)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 8265006115321614434320) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1116998268757835840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936862535504150670) (lf 765693303735009300) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641205973) (lf 8707709980683172020280) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9887797112474035109892) (lf 1116998268757737496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 837769598262853778) (lf 6936606350433440595976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206611) (lf 828753594659684388) (lf 134705007206611) (lf 134705007206611)) (node (lf 3285391) (lf 8707854102468317904964) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532897448) (lf 6936804508817045258248) (lf 105565532897448) (lf 105565532897448)) (node (lf 51132995575837) (lf 134148204068900) (lf 51132995575837) (lf 51132995575837)) (lf 3260741)) (node (node (lf 103914386137229) (lf 15033172020) (lf 103914386137229) (lf 103914386137229)) (node (lf 6912860231) (lf 801717702841729036) (lf 6912860231) (lf 6912860231)) (node (lf 8121098345) (lf 1098986069003108400) (lf 8121098345) (lf 8121098345)) (lf 1597464))) (node (node (node (lf 4764803079) (lf 8855446040869469945872) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 1117010363385823308) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192781) (lf 7305712375291212873748) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121032761) (lf 909828286778523704) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731956871) (lf 1117010363385823256) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 7231790284410349322248) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 111055640854564) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 945866979402203210) (lf 3293461) (lf 3293461))) (node (node (lf 1237015) (lf 8855256902879259574312) (lf 1237015) (lf 1237015)) (node (lf 103366643761306) (lf 8707709954294892953608) (lf 103366643761306) (lf 103366643761306)) (node (lf 778319) (lf 9002947947960004640806) (lf 778319) (lf 778319)) (lf 3408225)) (node (node (lf 1319067) (lf 13825065036) (lf 1319067) (lf 1319067)) (node (lf 7047094343) (lf 6936804511016068513804) (lf 7047094343) (lf 7047094343)) (node (lf 13429788193594314408036) (lf 1062963868517138480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1335372))) (node (node (node (lf 2751602697) (lf 1116985074618007576) (lf 2751602697) (lf 2751602697)) (node (lf 8633913991695749628042) (lf 9298239990318203011150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 7231970434992514236436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020088513050675216444) (lf 882808888037507132) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 114908697059469) (lf 10469605404) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 936823494652755976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794709) (lf 1098976173398310948) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 9003002015344788996178) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 8855392010868080934952) (lf 6107144219) (lf 6107144219)) (node (lf 138551351550138) (lf 8707800026287440527368) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876163) (lf 9003074050948594499626) (lf 1876163) (lf 1876163)) (lf 3457393)) (node (node (lf 6510092321) (lf 136355548954736) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 8117450174931155845132) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946225) (lf 9002857882564526833714) (lf 62129856946225) (lf 62129856946225)) (lf 1117015863829921888)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (node (lf 56627600613383) (lf 1008919572671742004) (lf 56627600613383) (lf 56627600613383)) (node (lf 59929625501773) (lf 828743699055018004) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443662515) (lf 9002947954557074407474) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 116553870114840) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 76972793782284) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158293) (lf 8707800032884510294036) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072769) (lf 891820485338775620) (lf 2072769) (lf 2072769))) (node (node (lf 10403094675) (lf 9298113862040845713436) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 990866690986606600) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 1062958370958917668) (lf 53332555816989) (lf 53332555816989)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 123156980039726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 76969035464716) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 891816085010481200) (lf 7852564517) (lf 7852564517)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1008885487811264528) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 8855401031261475225664) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 846758097833033748) (lf 1712209) (lf 1712209)) (node (lf 1117027414004498644) (lf 7674728341350577111096) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 702640716170477700) (lf 123151745384472) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 7674476113383164837896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 936839987327189028) (lf 134704470319253) (lf 134704470319253)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840616371656237074) (lf 7084333443002902364200) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136352328261800) (lf 7674674271766769500168) (lf 136352328261800) (lf 136352328261800)) (node (lf 123709890977949) (lf 882796790993518630) (lf 123709890977949) (lf 123709890977949)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 891789696731316236) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205487820840) (lf 108858631045168) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 123158389325848))) (node (node (node (lf 10134560903) (lf 10469212184) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1117015860944044108) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223377) (lf 8707664924895688933396) (lf 6510223377) (lf 6510223377)) (node (lf 8389615731) (lf 8707800052675719594040) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 1135030259721961496) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 666607518621007880) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430027926) (lf 129749620228132) (lf 14430027926) (lf 14430027926)) (node (lf 3522845) (lf 1098989367538286666) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 8265006128515753967656) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 8117450172732132589576) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305041) (lf 9003074048749571244070) (lf 15101305041) (lf 15101305041)) (lf 3228003)) (node (node (lf 1269903) (lf 16107044940) (lf 1269903) (lf 1269903)) (node (lf 7047012361) (lf 7748461250260765179916) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314358860) (lf 120953259130928) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 14631067738))) (node (node (node (lf 92918464454789) (lf 12214255640) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 9150593983432754987092) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 8117414150532183326740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549821) (lf 891816087292264508) (lf 16980549821) (lf 16980549821))) (node (node (lf 114909770817677) (lf 136349911810076) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 1098953083654012936) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 909828284765110308) (lf 696345) (lf 696345)) (node (lf 3309867) (lf 1098999263142936668) (lf 3309867) (lf 3309867))) (node (node (lf 10537361547) (lf 9150548923247225389096) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 8707854069482969071624) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 936846584397054000) (lf 1892547) (lf 1892547)) (lf 3424627)) (node (node (lf 12953329809) (lf 7600923345159537033262) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 7674737324360576057356) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 882803390479368242) (lf 62129454063665) (lf 62129454063665)) (lf 79168327057424)))) (node (node (node (node (lf 1335431) (lf 7895990169053459496976) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1080980466318344244) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 936830091722522644) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329415221) (lf 9003001997752602951730) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624500363) (lf 864791188308672536) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 1098976173398679602) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433477) (lf 990873288862040084) (lf 7852433477) (lf 7852433477)) (node (lf 1974497) (lf 8707773037675025088580) (lf 1974497) (lf 1974497))) (node (node (lf 14161207443) (lf 9298167905236374257692) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 7231925392399170682888) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605853) (lf 990906273405468708) (lf 68725718605853) (lf 68725718605853)) (lf 3375425)) (node (node (lf 103914386186389) (lf 12214255668) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 882782497342259212) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1062952873400696880) (lf 16443547845) (lf 16443547845)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 9298086833846011674640) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 1008919572671742028) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223439) (lf 936830091722620948) (lf 6510223439) (lf 6510223439)) (node (lf 8121147495) (lf 9002893914660080746552) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771370446980) (lf 1008919572671741976) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864371) (lf 9002641686692668473352) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 828755793682972708) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 945864780378947654) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 9150368779262130241576) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 9002839845076273135624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 7231925408891845099558) (lf 123709890928797) (lf 123709890928797)) (lf 3162451)) (node (node (lf 8117414155484147122316) (lf 138550948364346) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963883583311200390) (lf 990868890009862156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 945866977925742640) (lf 7315742795) (lf 7315742795)) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 1080949679992307736) (lf 13355835527) (lf 13355835527)) (node (lf 12349415560) (lf 8855392031758801862734) (lf 12349415560) (lf 12349415560)) (node (lf 132505178595473) (lf 7305739396888977145876) (lf 132505178595473) (lf 132505178595473)) (node (lf 2072701) (lf 8707854095871248138296) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 8264898035527627112476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 765686706262540296) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885333) (lf 882803388063301668) (lf 8120885333) (lf 8120885333)) (node (lf 3522847) (lf 9002956978249003581520) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 954855485617045544) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 7453376393276635529224) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 6936777505910978658346) (lf 942181) (lf 942181)) (lf 3211625)) (node (node (lf 2214830097) (lf 131955623329876) (lf 2214830097) (lf 2214830097)) (node (lf 860229) (lf 9002839847275296391180) (lf 860229) (lf 860229)) (node (lf 138554371817700) (lf 134148204068912) (lf 138554371817700) (lf 138554371817700)) (lf 16644595832))) (node (node (node (lf 92368171745412) (lf 13825064984) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218677297294) (lf 9150593984532266614870) (lf 96218677297294) (lf 96218677297294)) (node (lf 120410819158163) (lf 7305793440084505690132) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664527069) (lf 8117504244514963456060) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 936828446616682632) (lf 981870486713958428) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 100617260679318) (lf 9002758780282980319240) (lf 100617260679318) (lf 100617260679318)) (node (lf 8120967193) (lf 1098979471933243428) (lf 8120967193) (lf 8120967193)) (lf 3211569)) (node (node (lf 14698111123) (lf 9298140890235679752232) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 9003074032256896827400) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1098976173398310960) (lf 1925283) (lf 1925283)) (lf 3277173)) (node (node (lf 352291) (lf 9150449847353957941294) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 909804097522712588) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577312604388730732592) (lf 8117459203021131530290) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 548869) (lf 8264898028930557345808) (lf 548869) (lf 548869)) (node (lf 10773132748219717271556) (lf 9150666020136072118318) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551710789) (lf 945832894541742092) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 8117477217419641045042) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885787659) (lf 16107044888) (lf 2885787659) (lf 2885787659)) (node (lf 26941189333009) (lf 9298240000213807661152) (lf 26941189333009) (lf 26941189333009)) (node (lf 1744981) (lf 9002893894868871446548) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 990895279094595644) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 8855301932278463594524) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 801715503818473480) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 1062952873400696868) (lf 121510733439179) (lf 121510733439179)) (lf 3375413)) (node (node (lf 1286173) (lf 9298239969427482083368) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 6936642381429482881036) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 936849882931986480) (lf 7315726437) (lf 7315726437)) (lf 3408249))) (node (node (node (lf 1089541) (lf 1008885487811067920) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 8855301948771138011194) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 6789149498030877360148) (lf 114912858300615) (lf 114912858300615)) (node (lf 112434528969722038816768052) (lf 7674692312553558081592) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887580933094851559428) (lf 963875879145439256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 630578717843881992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 9003074038853966594068) (lf 64327672045589) (lf 64327672045589)) (node (lf 3187075) (lf 945863680867319876) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 801715507442368520) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555702301) (lf 120953259130916) (lf 53332555702301) (lf 53332555702301)) (lf 3522881)) (node (node (lf 103914654638229) (lf 14227767348) (lf 103914654638229) (lf 103914654638229)) (node (lf 125357547602052) (lf 747674510937079820) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927751) (lf 990899676335603760) (lf 7449927751) (lf 7449927751)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 8855401004873196158992) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 1117009263874179148) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223437) (lf 1098959680723877908) (lf 6510223437) (lf 6510223437)) (node (lf 66528440295481) (lf 9002902921859335503928) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3154239495) (lf 1080980466318344216) (lf 3154239495) (lf 3154239495)) (node (lf 64324987412517) (lf 6567707497755597504520) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653250196) (lf 103358119936036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3490065) (lf 936859780147445834) (lf 3490065) (lf 3490065))) (node (node (lf 116558232961156) (lf 7084369471799921393704) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 7748479262460251439112) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135030266232471708) (lf 7748569350945473429542) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3490139)) (node (node (lf 221199) (lf 131954281152576) (lf 221199) (lf 221199)) (node (lf 7047012421) (lf 801717706465624076) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 945870276460675120) (lf 15772246187) (lf 15772246187)) (lf 12215148598))) (node (node (node (lf 1122313) (lf 92364077334552) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 9150593980134220103758) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1080987069898670224) (lf 828743702276407316) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68726792364093) (lf 7305793462074738245692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26940249612297) (lf 10469408796) (lf 26940249612297) (lf 26940249612297)) (node (lf 65424633258023) (lf 882780298319003656) (lf 65424633258023) (lf 65424633258023)) (node (lf 991319) (lf 990889780730806308) (lf 991319) (lf 991319)) (node (lf 3309861) (lf 1098992666073170000) (lf 3309861) (lf 3309861))) (node (node (lf 3825410069) (lf 8265069178910537269288) (lf 3825410069) (lf 3825410069)) (node (lf 106115557187741) (lf 909801898499457032) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 891806191687614506) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (node (lf 7047094281) (lf 8707709956493916209164) (lf 7047094281) (lf 7047094281)) (node (lf 7449731119) (lf 8117414167024857743410) (lf 7449731119) (lf 7449731119)) (lf 116553870114851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562780467216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 116553870311476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 9003074034455920082956) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 8117504239017405317170) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 1080959575597105176) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 74773770788872) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933397) (lf 9002920916466635718676) (lf 5704933397) (lf 5704933397)) (node (lf 2072825) (lf 1098981670956892220) (lf 2072825) (lf 2072825))) (node (node (lf 5570256915) (lf 1134992876326453276) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136281) (lf 891787497708060680) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 1098986069003108388) (lf 53332555817045) (lf 53332555817045)) (lf 3522871)) (node (node (lf 51129237020685) (lf 11677564974) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9002677717688710758412) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062950674377408560) (lf 7315693637) (lf 7315693637)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 8855301925681393827856) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8265069192104676802624) (lf 1384489) (lf 1384489)) (node (lf 114363102478478) (lf 6936741465019331723284) (lf 114363102478478) (lf 114363102478478)) (node (lf 9298276040563618513108) (lf 9002857885863061717048) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9887797112474236461060) (lf 113254932774936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089973376620322978) (lf 7231754255613330292744) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 846767993437601828) (lf 121510330785941) (lf 121510330785941)) (node (lf 3293443) (lf 9003002007648207601732) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 123156577386536) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 7231952413996934955016) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718556701) (lf 1099008059235991588) (lf 68725718556701) (lf 68725718556701)) (lf 3293509)) (node (node (lf 121506572181645) (lf 16107044916) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 828739301008605196) (lf 6912925767) (lf 6912925767)) (node (lf 66528037642281) (lf 936857579513495600) (lf 66528037642281) (lf 66528037642281)) (lf 117658683621400))) (node (node (node (lf 4765048839) (lf 9298167898639304491024) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 1008926169741606988) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750395921) (lf 7453286327881157722132) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164280) (lf 8707773031077955321912) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745239183) (lf 1135024762163740696) (lf 11745239183) (lf 11745239183)) (node (lf 64325524332597) (lf 7305577260705321746440) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430126278) (lf 114354578391076) (lf 14430126278) (lf 14430126278)) (node (lf 3326229) (lf 990902975675990090) (lf 3326229) (lf 3326229))) (node (node (lf 1677910023) (lf 9150404808059149271080) (lf 1677910023) (lf 1677910023)) (node (lf 102816283967642) (lf 9002857859474782650376) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 945847188192903206) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 1319063) (lf 14227767372) (lf 1319063) (lf 1319063)) (node (lf 5436399625) (lf 7231952416195958210572) (lf 5436399625) (lf 5436399625)) (node (lf 13429734148749317144652) (lf 1098992666072973360) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 14228414548))) (node (node (node (lf 2751668233) (lf 1134999473395925016) (lf 2751668233) (lf 2751668233)) (node (lf 1433647) (lf 8265105231896812109908) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 7305757411287486660628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 14020088513050138345532) (lf 8707746011679214305340) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 114908697059465) (lf 116558702215196) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 990866690986508296) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967253) (lf 846777889042399268) (lf 8120967253) (lf 8120967253)) (node (lf 3326247) (lf 1098993765584797778) (lf 3326247) (lf 3326247))) (node (node (lf 3959644179) (lf 9150539916047970631720) (lf 3959644179) (lf 3959644179)) (node (lf 1135012671898730652) (lf 9002947931467330224136) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 828760191729549360) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 10805813393) (lf 138554572243056) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 882782499758440460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722695761) (lf 7305793456577180106802) (lf 62129722695761) (lf 62129722695761)) (lf 756683904919994384)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (node (lf 56628003266567) (lf 1080977167783411764) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132727140365) (lf 846758097832935444) (lf 51132727140365) (lf 51132727140365)) (node (lf 16309182643) (lf 945853785262669874) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 117653515960344) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 76972794044428) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820741) (lf 9002947938064399990804) (lf 6241820741) (lf 6241820741)) (node (lf 2040049) (lf 7674755369545411149892) (lf 2040049) (lf 2040049))) (node (node (lf 12013707411) (lf 8265105201110486532124) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 74773770403848) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605909) (lf 1098987168514752548) (lf 68725718605909) (lf 68725718605909)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 131953073193006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 801717702841630732) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 936852081955274800) (lf 6778560549) (lf 6778560549)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1080943082922934288) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8855446067257749012544) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465229) (lf 882786895388868628) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513980628) (lf 8117450199120411656248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 702640716170477700) (lf 131948912148504) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286643) (lf 8117197971152999383048) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 91266444738596) (lf 134705007206597) (lf 134705007206597)) (node (lf 3408135) (lf 936857581124190278) (lf 3408135) (lf 3408135))) (node (node (lf 83418980840614172431630340) (lf 783718699239850024) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 8117396129536604045320) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 936839987327270950) (lf 139103053766869) (lf 139103053766869)) (lf 3244363)) (node (node (lf 8117288054694580748428) (lf 123157516910646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 909804095509233676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1062958370958917680) (lf 1925227) (lf 1925227)) (lf 136350381572120))) (node (node (node (lf 11208302727) (lf 864776894657298456) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 1135030259721961548) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965201) (lf 9002812830075578630164) (lf 7583965201) (lf 7583965201)) (node (lf 8389615707) (lf 9002947957855609290808) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222791) (lf 756690504405811228) (lf 11745222791) (lf 11745222791)) (node (lf 33538661720085) (lf 8707529810309797806088) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211594469526) (lf 134148203610148) (lf 118211594469526) (lf 118211594469526)) (node (lf 3359007) (lf 9003074068540780544074) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 8855301938875533361192) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 882780300735184904) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890896033) (lf 828755793683021866) (lf 123709890896033) (lf 123709890896033)) (lf 3260771)) (node (node (lf 1237135) (lf 16643981388) (lf 1237135) (lf 1237135)) (node (lf 663621) (lf 8117396131735627300876) (lf 663621) (lf 663621)) (node (lf 1135039063399416036) (lf 1062970465587003440) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 15033720928))) (node (node (node (lf 756683911430455428) (lf 12482723864) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 9298167936022699835476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 846758100785922068) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980484317) (lf 909830485801779260) (lf 16980484317) (lf 16980484317))) (node (node (lf 114909770817673) (lf 138548935098396) (lf 114909770817673) (lf 114909770817673)) (node (lf 101167352135846) (lf 747672308155727880) (lf 101167352135846) (lf 101167352135846)) (node (lf 8120868889) (lf 936849882931986468) (lf 8120868889) (lf 8120868889)) (node (lf 3326251) (lf 9003074078436385194076) (lf 3326251) (lf 3326251))) (node (node (lf 12550643867) (lf 9298122875837170237480) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 9003001974662858768392) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 945853783786012720) (lf 1892515) (lf 1892515)) (lf 3178869)) (node (node (lf 15100813457) (lf 7896071250339426730030) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 891789699013197836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488510992464) (lf 8707746006181656166450) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 864770297587499024)))) (node (node (node (node (lf 1204363) (lf 8264925050528321617936) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 1008926169741606964) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 81370840072212) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 1062947375842918450) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 100060658843672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 108858631045183) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 8707854076080038838292) (lf 5704818709) (lf 5704818709)) (node (lf 1974465) (lf 936856481612562500) (lf 1974465) (lf 1974465))) (node (node (lf 12013756563) (lf 9150666010240467468316) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 7305712368694143107080) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767885) (lf 114356189265956) (lf 53332555767885) (lf 53332555767885)) (lf 3408193)) (node (node (lf 121506572230805) (lf 12482723892) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 891789696731217932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 134156258156740) (lf 1098981670956531760) (lf 134156258156740) (lf 134156258156740)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 8043735258429244735504) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 1080977167783411788) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 945837291111579668) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 7674737348549831868472) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798148) (lf 1080977167783411736) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538661834789) (lf 666607514057605128) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364932) (lf 846770192460890148) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293449) (lf 990900776652734534) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 819747494782468136) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 7231970428395444469768) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 9002812839971183280166) (lf 139103053717661) (lf 139103053717661)) (lf 3227987)) (node (node (lf 8117414157133615890572) (lf 12885524544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177349128326) (lf 76972793659404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 990902974870536240) (lf 7315742763) (lf 7315742763)) (lf 92369915904040))) (node (node (node (lf 11208417415) (lf 11274616856) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 8855401038958056620110) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429430990) (lf 7453313349478921994260) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727732084845) (lf 9003002001051137835064) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187857) (lf 8855193845887406506012) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 74770012209160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167513) (lf 891810587452260388) (lf 5839167513) (lf 5839167513)) (node (lf 3178789) (lf 990906274210873424) (lf 3178789) (lf 3178789))) (node (node (lf 963870385950048390) (lf 1008898681950797864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221977629) (lf 7674737322161552801800) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 7231925411090868355114) (lf 876647) (lf 876647)) (lf 3260777)) (node (node (lf 4362346525) (lf 136353669906516) (lf 4362346525) (lf 4362346525)) (node (lf 565257) (lf 7231970430594467725324) (lf 565257) (lf 565257)) (node (lf 138554573168868) (lf 1099008059235991600) (lf 138554573168868) (lf 138554573168868)) (lf 16912769148))) (node (node (node (lf 92368641532038) (lf 14227767320) (lf 92368641532038) (lf 92368641532038)) (node (lf 11745444006) (lf 9298167937122211463254) (lf 11745444006) (lf 11745444006)) (node (lf 8043744303020015894674) (lf 7748515297854340235284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664527037) (lf 936852083566051388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 936836693155233932) (lf 1008892084880834588) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1515577) (lf 7305676339897124077576) (lf 1515577) (lf 1515577)) (node (lf 991257) (lf 891816085010481188) (lf 991257) (lf 991257)) (lf 3244337)) (node (node (lf 12550627467) (lf 8855446054063609479208) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568176) (lf 666609713080860684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 846777889042399280) (lf 1990851) (lf 1990851)) (lf 3309941)) (node (node (lf 417827) (lf 1080959575597350958) (lf 417827) (lf 417827)) (node (lf 44535388921925) (lf 8707773006888699510796) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177937) (lf 891810589734125618) (lf 16175177937) (lf 16175177937)) (lf 6715371526736136437776))))))
set_option maxRecDepth 524288 in
private def p22469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf236ec78d0db91a963c686a48e7b1e3439e468d8f461a323bac7a70d191d6e3cf868c8eb31e9434647578f421a323aac79b0d1918463ba86108acb1d5c2b247538eaa159236ec7530ac91b6e3ad85648db31d642b241cb8db6072a36bc6dd03951aee36c81ca8d6f1b5c0e540518d6e014235cc6b900a11ace35d8050801f1acc00746af8d5e003a354c6a9001d1a96352800e9e6f07e42c68f369f23011c25c83aa867b0ddc19e43f187220fc2239c39308e531fe1ca8c7e87530e541d44f01872a3c027c3c39b1f0d3da62d58f68811717040454f7383ea3dca7b3c3991ecd3d7e1cc8f5e9e7b164479e4f8f80b23d020b8c37702e13b261cc8ec8874f0e541d34145872a05127c6c53b1e310996101826484d3080c13442678406099a1d2c39507490eae1ca83aa87470e541d143f987320fe21fbc39907ed3c561028f1484570804115422d840208b2135c20304d50ab610282ac8563081415844858736121223fc39b08fd089e100822687830e5c1e042b5840a0ad2157c205055d0ace10282b284db080c13643bf872e0efa1ddc39707750ef61cb83bc87f70e641fd43fd87320ff2241c39b09053c2e1cc8f0a9eff080c7bf4f55840a3d5239cc0470e711b463c486d09f1704640a44f898ae618c2386c7890e193c6e78d82a48e5f189c397877e9b331b343bf4c7f8b360eaa512c0d701a60092419c44d1065251e6208d99031a2ef244ec48d0942127463f448187361202431c0cf05051b5639486d4875301041d4430d89ee13bc26e88ca86130c3444e88650612218a44ec321061e251a186c323061a0c7c44e494f990e123c75444818c2e1202450c94f1141120609184808def1c6c37b494f944a0c74183894e944b25641858a2491432284436830511593e1e08c84829f0b006c03b42a583fe0a924fec28f13f93e0e1cd811909011d761cd84808d7f1d2c35f46f98eba1be27c0c56504361ad43ad4f7f8b8e02741354f7d8c3e19b25fdc1f1071509860fe808704c12fb65fd8f7d17da101c6054f7d97f63df42028bf09efb102c5fdcbff17f6106c5f44ead881a1024756408b83fa022c13046f1883e163c2df838d03fa021c01a82610de20e7a397c74b0e5d3dee086803705ba12547928f798baa04da366c74b0d991b3e38d86ce9d2f16ac74b4f7788b63dd6068842e8ed71e4c3ca876a9ee7033c07f4f398b1a00b479c4f718b2216fc0fe80871e7a097c7b7c7410dbd3db60b284a1026d3dae045825e8e031e34380410393a6172c4f540fd8206074407e481b85120a4c40d40fb81a203ea686cd0d0b2a164475a4d0d9a1a163468742eb86f20baa7b4c2ef1d2d3d9e04983f89ec7176c012817303b120ce22c844110653c5e38e879d0df102fe0fa80cf020102ee05d8013017d08a610082289d93024c1fd4e9784023c5a5fccbf91d423d8c74b4bf997f210242038c0297f33b2420f8bf89ecb05b42824f63881e101c5f54f6181b610ba7afc09307f911ee23d85089ebb2d4c5b6841f15693d5e2a481ed1eae154c7adc7250e9f1d443a74f5983ea04027abc1ed070905c632d817106790e9e02383a69eab185c09182b09ea7033c0dfc1f501f106f60de81cd037d288e18e830b14453d462c5820c8d7b1b843c786bc9e9f010c0a04f4d81e602da7a4c1171e913d2e0c385449e93010c0d681409e8f06cc05e4f458ec61b8a072c24d041500a6014841901ca02a27a1c24704153d062b68567077d3cfe33084a70c513cf60fc8033041d3cee2de85ce9e7307e479bc2d9041d3cd637587608ec71e0c3b14f33835203c405a4f3185b21cae33186288de31cac3784f29807a3ca2797c15d05f11cae3c6872a9e5b17a42314f2b8032004c03c47358e6a1e3436f4f2981e601e2793c495021a04e2792c59505ba083a790c15d09a51b2e09c85d58dca052e3b386ca828b01141d34081829600540a2407f8102004403f45d187323c822adc5d50ab61742791cf1f02813c862e3809d07f53c7e08a811303b13c6e380878d0eed3c3e1ca8427074e15a41fd46ef840a3c3a003c00700063c6a35ac6b50ddd1da634685fb0f361d763ce87688e671e3439a46a78d4e1cca39cc3950e711d063c686f08d5b1ab43a046ab8d561d72381c6ad0e053c763248bc29e3716f41f746ed8f1e1bb239cc59d097a0ea2379c395074d1ac635887388dd71e3437545df8f061bca2edc15702b600920acc5df0ad2176a0aac15902aa009278cc1790a113c5e031822a87070dd41c14f15822e0ac231cc07300ea0092319c6390ad618ca789c4f109de13644664f118bea17cc7304f0f822e18541584f0d839e074c0dd4a4d917229542728a4c9e1705d40bc83fc9cd339a4727841f1c6539a620784091c75378620f8e6899b30bbc19742bd87c639b2105c1f904150ae61008573055608b215bc2b71bc20af468482b91bd90ade66c82cf056e0b2c6764f0982ee0d2a15ec2bd05a6336a783ccc7058e35c26f0cde119b33c1c16182d919b13c1e67e82bf1bc537866778de1058e38ba782cf050be617bc6cd4f059b3a17d4746483b907628f62248453087e28f241dc83b14a6115441b483b888e112c21b883a9e07016c02f81d890470a3414b88229e0301141d54eff8086052277ecefd1dfe00a40168b7e9dff3bf455f803315453bf60158031006e2a9277dc1ed0701) (q (ReplayFast.packedGroup 6 0x40e681c8746a10b123c2468ca4a10715a42b38427077e420600c83faa0ff00ec107507d806600b4557507b803e02f283cc231041541de37686e0a0eb1654305820d054a1c0436f507381e640ca838c1110c1e11ca837c357134141b63758218a0d7006405c5033807a40ca834c01520cf007c05b50658f1a400c79b5063802a007c05c50618d061772395c4950c121caa82fc62720bb13ac238505b9e8a173a82cc167026d415e37a86c32031415614785ce911b0a3c14b888ca0a7184c3ae50518b821e9c045504f81461a92826c5710bb9412e35585b49d93170c764472d8e5a182c3b386269283250449f50498bae411e2bc8630a08b0abc1568573003608b2821c08701513f6e2e3809d04d9293601682c70e51292e20085ce916729345258fdb1165404e0b29012949b132452684e309d622d2820c57107f540fe6cc8792a07b1624164903c8d7b1af4105501382160b148094f2d8846037c796503d8c16409a81dc6df0dce1a9436680a3027140e63a186e6a06f16ac031822ca06b00dc1688163202540ce03c9031803202da817c6df0dce1b8c39986c30ec60fbc05484450b9d40b604486e70d8602b2815c4270ba140a602c83c0a04f19242508626a04b167425b8f00a047170c2eb50218d8202a280fc65d0bad407609b8d990c4d406e2c385f10b9d406604380aca02f007c0a346c18d821b8a77fc1af1dfd405632489b0a0231b8435586e30ec6162c2f89010a02704dc2ea8728a023173c807c55f0b69403601b81370baa0832805c60f022211c2804c119028d401e10790058c4e400e3b386e4a003010437943a98b3a0ea27ffc60b0c4d25064a08305061622424a0c861060e25027fec057044d3fee286820a9ff3080c100827e9fef318472b82dd19ed081e01b82069feb16740a24425819210927f9c6bd04193fc60c185089fdf032c06680249fdb05ac32c833c8db71ba436d4feb9bb62de41228d2a914309246694671914219c2584cb091fd633e41228d8c9fd7094c1268cc496132c2459c824715c53fa62ed84d49fcf024405e41038206279a7f2c4e711953f8e27484ff14f93f864f484ff11093f7e27c84ed11913f762d689889da313ec27c84e111993a665f687891d32107c7684fdb89fa293208ec121023a07627ecc5cb13e1246e29285270a22246a7ebc04100f93f5644585cb110d3f4e219845e922b1494293851f12293f46008801901793f360f28fcc9f9f07cc29e85589f9b0d8418983809f37195c28c8f6c950b05dc0ec42b985723e6a535ca6b15093f2e06d84309f93069c78f4fc7812217141344fc583da0e0a535ca59087229aa31ac6150c693f0e23b84d29f7f3efc0be82ac9f83012c10d4fbf9eaa1422337c6570cdd3ef61638b1a9f7700fc03c4fb982e604f40db4fb7822e0ab27dac15d09a93ece06d82829f63006c0a04faf82fa0762398c3250e613eb610e827e9f5711dc7904fa9808a31fa7d3c03f0f4a00927d2c1d502013e8e02083a49f4305e429a81ba9e4b07b47924f9f822e051a57ccb6b15da08dc57c41978706065c369c6d30e491d2e5898da507c2372a32dc65b0e95089611282a9004905d60b981750c713d8e0598f629f3b05cc0ba80249f370bd41584f9982ee0d327cbc173027a06e2362c6c50ec9179e2048daa884b179c2124f958d561b82785cf0b08653e4e02c80789ef70d8c1c14f6d870619bc79fc77d0e3d1cc610e82fb03ae0a0a0e3c045074903a60e380e88a1b1ba4398450b8a1a142c23b85468f3315ac15846c7808602da074c3830d8e03a2393c5e3051a3cfc38dc7270bf114162e5853102da195c1f6866f0e36141236ac6d50f313dae06881009ecb015c1144f5b8b360e8a7abc5e108493d462d583c08f2f036c140471b8e361e5a7a1cf450ba53cfe0ef83828d8f1b1c3924f3388ee3e32798c0cf05013c961c18efb9eb60de2756c09301791dce2088bb28e4f1c9c3b9494f8f4a01ea3b8c3790e9e1dc2450c77d0e99206e1208cd28f4f1bdc36d46f19b1e355c6c086f1175d1e96029805503b11e8e35786d88f43072c3ac479f803201da3ceccc90b26335a3cdc1230c2e0aca3cac89d129d1e4e0158f6c8f1f163479f478d8b2a3cc21bac3751ead1e262078eac86130c244504783852a206a3b7c1f91ef51d462e08f6a8e97152c7b24747806e3c92394c1f91ea1154e01e8f328a9b162c7a142a383fe0a8a103c1f9040d0e161ba838484c707f4131425f83fa097a1f9c39107e50de62a4855285db0de4176421b83f6086a10cc1fb043109de1bd827687df0e441f742e986f20ba213cc37b04f108360fc820c841307e4104420f83f2083a153c1ff054d0e7e1ba8efa87030dd41c0437f86ea0dfa1c6c38d073d11c61c98470876f0e3c1db446d872611b223ac39308e911be1c9846e8a0b152c28244258a9a109236bc7290dad1c9e39487268e331ca438c470f8e521c3a0e5c75103951b4e3a886d28e771d4439d471b8ea21d1a363c7510d8d003e38d800e8dd31c6c37446c58e361b12382c71b0e091abe3a586ae8d871d2c36147438e961d0a359c76f0d651db63b7876c8df71dbc37d46118f12184235cc7890d711df63ca87928e271e5438947558f3a1d5235bc79d0d6d1c463ce87108e131e7438447678ece1df239bc7830e6d1bfe3c186fe8d831e0c36046fd8f1e) (ReplayFast.packedGroup 6 0xcf20c2c0411e962df40448af503f2011c56c810d0052009c00a801107260b1416b82d116562d3c59e8185081a2ddc5cf8b050b822dec2c58b970dbe1d04130833705660ab430182ef1ada2bf20c2c01300822bd40238ad9058a2cac16b8b4f05a22cf47a58b7d03f200a4013801500223e0404486df0dce1d0439986c3015a02a40c3818f01be2ddc3418b9f160a1704130875107de0fc419b826f08461404156836f030a0374178838703b13d2e020804715b22bd40138015002216447ca8f81081e1b7c3718f4b0e661d8c3d18b6e9f2b1b0c3738f81972e2dea7a5c0890b7a40ba796c2b3066e0cfc3f38b049adb17043a086a50dba085c3a84d55867e3dfa68ac6cb1e7934461de8ae8814716341648ae105660cdc19f8add03fa028a67fc3bf15d10a9e19b833f15c20b241534cc187822b3a65ec33f05de0ab2659c4cb159d32a62e28b9f1fe209aa5cfc683173d324601483a297530b6c0c68f26956f1dbc55b8746973f17142ee4b9b8b8a17625cbc58b041e082c16282d1045e08dc5958b3d15fa0bbc84a857304552e4e16b818d0d96083a569c5c307f52ade36f86e50e7a1d9c82f4ab38ae208a2558c5c707f9292e7ca820a805301140208047004e004c2ce859b074201a424780288fd3094c66b47a7a01e17323d1c5bd081e0ec42a28f2d0b9d1516044840f015100a68428029091a2b62014c5690b0a1e8c014848d191e0fec1ea8c8b084e0f9c64b4029805212346534029805212346114029881e16f4044824d04161b7c37386e30e661b0c3b183b107e200a405480ad0b9e174c21185010a2e037c0c385e90cba118c2a28c908f4712345c7414b8b7a17bc5254069804e0054009908700d20fa40a54799867e0aca394cf2105610ec604485bd2125052e2b585690b0a0e4c56b8abf15b22a8c304814b1e7a1b7c37386e50e821cf436187670c521e3432e866115962b4c10d8ac720e214041fe854515a2061c044840f0159086e1598337067e1f9c561414b83f215ac2c282c705b20b4c5638acb15920ac415982ef066e0cfc5608ac30b4a028e2df87a70fcd01a62b585690b0a159c013801500260044086821b0c1201a40a58af3154a1cac57283b10e8a1cf437b877701460b2457082b30d530cdc19f87e715b90ec61c9847108e6132428083c107fa2ba457585a3011216f420787e907621e8a0a5c609021a0e4c0fc82dd0d522aec394847108e6132428083c107fa2ac455985a30b7a140c2b28ab70ece052c3148f270cba3d2a394c1f920711ad637487468d530b7430486a90e8a1cf437487770e5216cc31346a98d521824086847109920f042658b628d530b743048f3d0dca1d9c8134069821a15ac2c285670d5201a435a82dd17511ad6304810d0b0a1ad45c982c9173e1e625c9c3e70ad2159c6718b970e7e1cdc5cd840f19c20fec2138b9297370f9c671856707aa337c1df90830846338404485bd07dd2e5e23884c907822e4e1ea8cde8f331dfc05146b58c1233ac16486b50efe409a35ac10d173d01a62c28567172601a4117825504821ad467d8ba519711ad6304810d0ad615a42c285670e561e64159824104aa0f5435a472b85b61cac0c6877f0d9a3c9a35ac3930d6a1bd43a1847108e6132428083c107fa2e6a35acb9705de2c22034c5670b0a2e4c304810d0ad615a41c9806905b60b5415882b30d6a1d142388473099214041e083fd07aa2e6e19b8cf319fe345468882ef067e103c6598cc10fd2169482846b5866e0b8c37b86b517362e5c1778cfb19de1f9c19f8cbc972f0cdc65c87e7195e0cfc65447e78b7e0982034c10d07261f9c3bf87810d9a01a23f3c5850147182481340699e4e04dc0348a0f0fce028c0074b93821a0e4c0fc82dd049a40ea354c609021a0e4c5cb8b930d522ea6126820d0dce2e7e36687928d532e7c3544ba585de08aa354c609021a1d143548470973f0e4c3048b93021a1b3c3c94b9b8b4a3f025c9c2dd05b60b5415882b317462e6c5cc82e305de0cfc5c88b9303f61694120804b0b7e3e025cbcb9f05920b745cb4b9f973e094c1268b94973f18240868165026e1b240a5873d0dca11c439486a989920f041ea8b9e843715ac2c28027002a1aa45d28abd049a086c8098bca843704345d2824d206a086c5ee46ed88b60efa10dc24d05620b8c1778ba90b4a012c10d907704151aa6086856b0b0a009c00a8393211a34bc5be81f9049a40d473290971c46426416b82b105663a4417182ef067e35546b685a50096021c10d86ed0d51426669781f916fa40ee81d820ca12f09340139012a11b15ac2c28027002a0fa457a89a7058a0b5c5958b4f212a0acc57e8337067e08dc8468b04a12b0b4415882ef1679424e20783eea1130bbc158503b8dce1b3409b8a0f00d240ea843c56b0ace009c00a8011210e328c6528c1f15aa2e2c84484c90782132c6445089a1120f04847c3d3191142362df820b1ede0982844c60908d63c848468f3d0dbe1cf423881112111423616390898562314a843c46b21120f042648f21211e421c5bc908d1df1423e6068ab9211b05948465087821a423c0b29086a11f04348468d2d211e42467bc8f3ca11f0b141588e20a11b043430484710e8a1b3c09b82c905ba0ac46745089a112344c7618b61211705943b75089821a132c1e9908796f62bc430481f908e2))) (q (ReplayFast.packedGroup 6 0x28c8308af2822301040238abf021a182424380130022044457981710e861ac423984710a0213241fe8aeb0762132c2118d10831316841d98cfe822304440b8c77f0082011c55f860915e2162481341118082011c55f810d0c12121c01480270d9a1d0c5d48f2708e62b940c3818f0a022bbc34185d70d3a150a063c111029e32440b880c6830b1b343a1905d026d05c62ca848705ba07e43048ab6821f013c10c40c7829e16543048c91090e01040238027018e062c10786e50ece0612063c14f0b2a182464884870082011c01380c715920b4c10786e50ece192c31340c7808e01040288111029e16543048c91090e00a401380150022031c10586df0dca1b843a0873d0ece1aac23884c909962b3c1e085730b42043c56a8ad70c9216d431185e9203d031e11781890ae60ac417780c7158104460208047004e043408886df02e1062656a8237174a2b020b8cac50a9a2b52088c013008e0104028810d02222b1c0a7859503f21824648801500220e4c3a087330e7a05c416c8acb03122b5c10d857303fe0ff456885bd07621b7421183bf075a2b3a0ffc609090e010402380110a0211b426483c11965062608680470082053c648805102e20b64565846b03121a0c2614189805217720b8c047008218240868595004e083c3728767090e16540c2410f8f1a086c5654051829e182464884870082011c01380150b6e15e40288111021a2b1c55f8595021e1b7c37287410ece05c40c2c6270c922b520b8c2d905662b2c19b833f04c22b0a087c5950af2083c16982b115920bbc560820b018f08c456240519922053c08785790b6e18242438041008e009c00a80110726014455f8ad103f2165404480c70dbe083c0c582d905a60acc1588acb15920cdc19f82ef15862b04130820b20a21bd410a86ae818f15c42db83930e7a1b74352847109920ed466040519922053c2b886090082014406381530e7a1ddc81e8af0818f053c2ca8c9100a20b240ff8609090e2ada028c04100a2031c0b886b502e2165416e8609090e1d143c084710c4e13ac3b7417180820144063810f0ae216dc3048487004e00541c98af315d62b842e2808915ba054c3a287430d9e1bdc00781710db2061457182d520b106162bc85b705660ac419b82ef04c6085c56d41718b122bc20a9c487008200440c48470818f07e40fe8af30b8a2b72028c10f0af215c40208027002a0044235858d0e56014406381f915d62b745708ae5081e0cfc15a8f2103121faa063c58d0b6e18241c98153018e1b720a9c051004e163439585790082005436f874715ba2b843cc8ae4818f009c08785710c12121c020801107261cf423884c90782031c35283b515d20b742749090818f02241d78b5c80a3009c2c6872b0b6e1824243839303fa031c02886dc818f021c0fe80270b1a15e42db8609090e010400a80110dbe1d1c0638ae080a3021c0fe874104c2014412f410f8af216dc30484870082011c01380150022170c2e383ef021e2afc5798add021a16340fe8087018f0e1c281405187261cf4352847308e2054c0638217076a05c43898050821f0fbc14f8011002a009c0238041090e06142e385c30b6e18241c981f90b2a11bc107810d021e1b7c3728a8b15122b5c56187410dba1d9c3c68f7104c218a431385e50cb218f43ad854b8e260cf21f7c041008e0fbc2378111021a2b1a237c4870b2a004400a8027008e01040c286090b86171c10786e50ece18a40fc85b707261b7c36e873d0ae211cc238854b0992195c1e0846f0b82132c57f45c18c8207e40438f710d4a0dec2f28153018e085c1da86b30d1911be5818b63010e0ed435243ef8022005401380470082121c0c285c70b8615c42db860907262afc5798add15c204342c681fd010e0e1c12f826f031211c43a286ad0e0a003c2b282a5042e0b8c1168ada831313242658188870f15c42db83930dea177c3a186af0ea611c426483b5031106160c2818b83160b1c1648abe83172b1c16e8ae0830b171c2e185790ae218241c982b305620cdc0c28abf15e62b7408682d503fa021c3f38ae30dea0bbc3a186af15b611c402784c903130f0457441858b8e170c2db81f905ba16541698ad715862b243f382ef0bbe2b043a985a515a9053e0208047004e00540088ad915ea06140208027008e2b640868af51922121c1f78b7d0b222e4c5a7814f16d2005400987410e7a06241628b2b03160ff428084730c063cb20c5c5790b8e0acc58283370fcd062639e87410082009c0238ad9021a2bd4648848707de2df42c88b93029e2da40fc8a911526004c1c98d152122062c0c4818f02c211bc1fe85c7160a021c3f38f710d4a031c0e586d70e2e1d241c3865b08e511be243850109d211ba1f7c041029e2da457a804715b2043464884870052009c00a801308d6170c1fe850107de1d0439e847320e2158c2ae860316562e4c5a78ca9160a140e130833705650fbe0208af5008e2b6401380150022061636f8f80829f01040238ad915ea32442438029004e00540088f4b16fa06141f78b77029e2dea1f7c089021a063c206850302721b24399873d07e2158c239414f821a162c5c98b4f011207e45488a9307262e7c5cb8b050dbe1b9c2e087410d4a1b341308751027204dc063818b0312053c0e586bb0e2e0e1c36e8d6d0b461ae21c3c60d0c1e) (q (ReplayFast.packedGroup 6 0x1e275ccb6d1dca0f5475c4f9589f227b2087c5a9021d2b0e56189329e27047c7894f818dfa1b841054d1581f2345407e493195d624c27bdc441125d1b0601990430d82082a7b8cad7058a2ca2651ce1f058a328a0c5c18b15b20b145954a9195222b5239ac73507e12f2601b820a95230b145934a21858e2f223fdc7fb12622054143899691f32a4449888f9102920a650b8829088628827b7c1b306e508e61288239196d201640488051ea311044034ed19e2239542f88e52929b21ac4ab83071299230e27384f31185345e7688fe311a1306e68b8c1b0592337a05ac08f01693d3604980b89e97010403c497390d6261427589729e5b21ac4b684f112fd3c9e4bf84fb10d52e5e0228b9695b7018c1144a3195b608f4578422b946210f451b405f80be08aa78dc18b15e93c4e1a082b29b3313ec7ef4c959b323252363c6c714e936662fa85f31945325664a85f1192535b60f7845f020134560fb845e9a2313ec4434cff8026006403e4cc180ae015417e4cb3867e0bf2654c01120612ba61e88ae897c30c4c493480d901a2f8444284e311012f8627e84eb13c1203644489e909ca278a05ac1a101691fee3fd8289052a203255bc043156d2f7e27d892e975313e44094b9f89f2275a115c2f304551fee3fd828f12412e4e5cf85f317252e7e69585f51a412e5e04781a101792e4e2f88d1e96ef0a344c74b69851a26625afc02b15cd2a2e54589ec96bb21cc27e89ac960b13e44424b039366172c4d14aff8362020257ec879052e1fc2575caeb051a0a4c4904aeb924e0a244c64a8b93ce13f4443478b95161e2a570c16510e52b760eb80f895a30f7471d4ac7852e205a561c92f09fa217a560c28f13312ade0d690670281203e55b828f051a203a55bc98d052e2032549c1b30175206614b881891df268418d88788a8b0c8443d40af825a23ba055c6c30a89000e057800301552a46548880f05261fea494c9bf052624a2548c295052e249a4f5c9f1111613f44f5427d819e09f2545c76d0bed26f61458996937726ec1b08353137926ee4dd835b13952a264e489b10626222253ecbe1080e2f7a530c0cf14bb07bc0804a4d88122f9a50cc1cd03aa03e2508c11b056105fe1a68f9902fe02f2505c0f3007a02e2496c1ef0369241602c83be815b003405648fb83de03e2152c10b054923e614889c691a7006413446bd805a1af2153c495054d22fe0198d14915f00cc8484225840a0892286c58d0a19229616390748def00cc5c946d9848e404215cc05f05711ae637b86d8861b0c3435c42178b2e085a450c0330415190616486408297161c0a540e5805a039242bc03b20f9210e1ae8fec906f077c7bd483583e63e823a3c1f90e8d1fae10082031ad209c46a447b1839a075407f47af8f960a143de479986da0dcc0bb834e8eff011475646b3892a1aca3adcb09048609445784753810e16fc12f47518a0e0ff23a4c63f05d51d0e048808d05011cfe0f985588e6f0b4416a8af488af01841de445580ba0762225c44b08aa114c22388368897112c42684491069112e22b844b14a51cae1278255114103360f780cd03b11bd639587370dee0f5437a47378e561b645a983cd16ad1cae39b86f70e561bd239bc6d916a11cae37b83e71d251bd637a8e9e8def0f6c37b42198b4a086238bc717058a0b7470a4717992e0b1c62847138e260b1c1628c8a8e27313416e8e008e0b1c1471082dd18a51c1616382c519491bde1f083c91d6d1bd61f383cf1d291b6636c8b6b078e2d7a36cc3d907862d8235ec2350d7a01c236bc0d103b11b2e3d787b10b051b1e3218fe31fc91aee35d86c7141604a445246c7825e04ac44846bb90ae23e409689048d733c4c4698f1309be29f2170c2a105c1085e01d82168d6b024413546b3806e0b7415342a58c160a92358c4cb20151abe02b80788d53185484446a58c2a18c2341c0370d96083232dca5d14e6110c42146418216182c78d903c8c7b07e43a38f6f0ea1022e7b7808a8c4717542db460f887a2882306c1ad0d8d180e01e80911e991796086848f20b1177e24a86268bbb25fc21e89688baf400c10645c19436139450c45b7806e04da2d0c24d1499153604882688a73166c0a245378c92188a286c6610c45140e00f814088df24bc49684e510bd11b608b814088d700cc2a643ef8b4a012c120821881cb162c07243b58b16082a1d9c03f04ae0ec602b807c875f18541d6c11705650e1e30a8798856b167480042a78c1205c4793429f89fa2982131c5672099098650988fb0a2a284210dc59b1f21085e1c6850d20fd08562bc848483ff185415941fb8872110445b41dd915e113445f4197867e0db20c4c03b1ff60e320b8cd990c51054e16e820c829f01641de40e98a62114405281dd06c60a5c074819682232e0461d8409186d031e10082588147018c7a84051818e01040238abf029e3244028811105aa2b8c16d8ae50316043430484870052004c23584c301462bac1fe85010a7214dc23987450dee054c35485dd15e5054e1c4836e814701040238abf02220b5457182db15ca062c08686090052009c00a80110726022405187450e7e1ab4382873720c22bcc2c685bd0762054c0fd81fd15b62b7417782a70559054e211800f03121592051c041008e2afc08882db15ca04343048029002a0e4c0a985730b42) (ReplayFast.packedGroup 6 0x368424e849f188d136626c84f1110127364e689d30882275251fca3f0806104c74e4a3f97e20ffc5ff4a3d947a3a4c1e88e9e947b0f741e28eb6940332dc500443d99aa28f421b843d147d326e00b801d00f922761e283dd07ae3ada3cac795113a127c2458c9a8c8337546ec8d790c82310266aca3d086e294a4ffc28513fd29961e183d91ce9281610490030c5510de51e8447086e2992495c59b2001177649585dc9403333c6e582371a6d24e61428a0081f707dc22d80fa9037033c07c477192720a141498a048bf31dc42fc423b8476206a514c0fd1432241c514474b8e9625521c2c71b070925264338951060e2522499c92710be0c844994afb9632093466a492b9ef624aa53cc71b070528c62d985b114f108ee11d8afb1461297e2728a5e9d33219c4b1832112a1393e2c58ef88f3b1e742ca85971b59379630586289b4336b42508c36946f010c2578f8a9037206c58b8a3715bd206e6d0881b1955368612682351a71366658b824b15bd2bde00a907a946f093411b8af693f318243144939946e0a244fc474b92fe0a3449c46bd8e961af41ec83e716191af658b83db1b51012e02586bc95f341f427384f912e109061208af899d713e427d886c996b16cc2d88a58848333ac120824d196933ae68f82351a91208e30b882297db00dc5664b6d8b22083251ac58f1a19281e5038db5078a36a2503c3d107ba3682501c9fd162e0f7c6d449fd87d20f7458648b793fa22dc6d483c31b6927f66d28daf078e372a4fbcbdb0806393a23fc11d08fd17ee2d685fa914b042c45248b7879a0f646d048ab9f86150a38cc5990d49152e2a5874886ef0ddc31f830305421dd43878719111f1d240e2c1c506791e265f68e990f12108420e8e9c8e1701e412d454b8a961c2a446c4fd116d05b61b2816c833304a40cc484d84ba0bcc12d484785ae325a416ce530c92395a334c77d0cd120ae8348f4e903b20743f648238246120a40fc03d00f1207627f87f28ff3208c3fc881c8fef1fdc40f482390460a3c1458a348fef1fdc14b882c904727dc14b8a02903f207c42647f990560a3442347f7946e0a2c50247ed8fda1fdc51c828b140d1fde41189fc8fdb1fb442847f38ff222343fb828d0fe520b614789f88ff322ac3fc828b111d207e40f828d10591fb641188308f6f07dc068845b01fd1ece3db84ff09f21eca3dbc7ed09f61eda56ec15d101929c670a82bf1a45293e6808de5058e3a0a51dce810be239fa517cc21059233aa2f9c5f30bea17c45b645f396d617cc5bc49018c2a0ac2216c0d1085923361638c5486bb24041ae48c991920f741f48b3e919339b41ef8b4a9187230c27484ff09ea29c2461c8c31192136c4664a298dae117a513cfb51019241e0e78adc86bb28ec483835d144d2826406839b1fd11b4e0e790748d8f1354406430d861a366436341df8c2a3df20ccc35f03be1b4c0cc422b845628bc220844d1451240e298851d149d2406481890106aa2822481c35f06a6240a843c08f011a0762842c0f920ff033c498507d930213844ba40998132076283bc19b017941c62c084829f4b07347d244c18982131c30986309efb419c2624657839e41c20cac14d05f905b632b851d02da06524fac44113e9225e2738896935700741df41df83be0d7c1c043ed934a0fb44d546d59386264c1458810832b065436a8f7c91d323a44738355133d23a61af835311d141d60eb8100a0e3075c07f503da07a1fc2830d061139105a603381688f17187c2e5878b0c9d27060e9850893232704146899091cb0a344724e6f93420a344c54a4d9cf22934737488386ca23aa282c88b0a0a220a836c4d3099e056c1df439b87360e5c2675067840a0e6c30b8582a09b13a44f047ad8f561eb42c147dd8fb61f742c149df807a01f2279c9df111213cc43f49df89ea13fc4ef504390be13fc4994a75a086413444240af815e21cc43f812f10a91d6e3ad8a75111213c44f44a7589ee13bc442475b94ea21fa340c6810c65093e3ad824f1611418640b828b1331417e29289bea0bb0c4c4d84c1b89aa306c2675059812a09a253ac4fb09fe29d2828c4fd12c54136276887ea08713ec27a89da95f7091c1188afa91df23bc190831510e532de65b9042960b2c1432184fd1fc1410e68f82311a9132de123823d196908ee129823b048a32da81ec871051621e2133c33f04cd40ee17f825c9e37057417e4bdf97be217a489cee7048e348a0c5c9bd0e260f540c5412b8256244c480412b825204ac50e4913825a244a057cf1b015e239a78dc1290256269a4dec705137a40e469647178e2e348c60e82c919c5062e0c58f1aa0730b2416e8ce8a06b204c1478994a0631a540ac502f95e20b1c593502783de1b5a80fc69302b13bee19782589837055c2414aed9a1609145ab49c7938e094c1238aec95d705443a449c79a3e09145b5439f9df60e7a3c3c77d0f0d26f63828c1e8e271c4c60d499784b60874197825c901f203c40a89bd138d24c64988aeb138e0a144cb501390f221c414688869fe73fcc038501180760e3253dc4e914f528be21f8a2ea01f0d140ec4ffb938a13f44e449e389d2278a4cec313060e2672722c3d11c8939a67348bdb179e101c5e84fed9fc213e427d88889fcb0a344ca4fe389f227127efc3d31d293f060ae82fa9f4341b436f4f998036)))) (q (q (ReplayFast.packedGroup 6 0xfec8008427164a11f61e98dfc874301a425b810d024a121c09384190de601441d08ce30e2e059445743a180d212dc09286f300a20f4c20783a12116382c2e98e00874333842e98cde824b1064207859d024a382c70a8e21210628b2092c0690832103c210812513ea0e842558e1b07a20e521d0ce051c2e420c4ff43959c0e420c6fe4125872a01a41d0856f024a009402484870832103c23e8ce119c6420c515447d821a0e4c01881f905ba1d1c45f904f0dbd0496034859d0ace121c018840f084211f40928e0519c238240e2ce0b0c12192416e8a5c824b006c082812707fa14040928157078228ac0e28a499c4228b61e88e00945733a41e88cde838b1d1c36f873d038a385c4ffc3d11bf511f6255847d07fa381a4f9c2dd115d01a60348015074901a651589ff13e6019c09385c901420e8c7c383a500d20fa470b49ff945a27fc4f9840f12a20fa47044a2d93e610841f48e1a945727fc20784210942123c5158a2d12a23e1c7054a2d9f0e3872515cf871c3127fe2b583a293eb383c70187511c1927ce20784210051255630989518a0e120a014c3a31f460e942b48b251642004c0148751164524de16382d905ba312245ec8bd058a0b5c6f648bd98f60afc62b4893843a0a0a447c307051a0e12340c4b70d01219613887529087131c3a884c48fcb057479782fd043a0cd23f1c609021a40723f0c0931eed07ee0f781b883bb077446888b5087622f20eec1fb03b91efe19a82fa8f0b1fd47da42658592335a0b7c5670ae618da04cc35b02dd025613280950131196632c8c0f17e6104460247078b16082232cc6590826107c77446599d6a1064751462f9cda39ac1e68e6686ef0ddc4a889f3051228aa1bbc93713fe2582090c73f024206bc0f98f7d0e0e1e1432c41219efa1cfc29e81f30e0e19641cd86a10d3a1a64349812102ba055c32b80b10366210c5e88201040a18bc19782b7018e1f8c3df87e10fca24c41bb412182b23e8c1cd84d309aa016409081d90dae032c07580cf07f228b44df89d5131e273c146863309e1210e07580b103461e947b14121824241c47ce4785833e195c26987490b023dea3a4c39b09a6076408c8fee8e2b2fa46fc82c5190d1c464d884ff11251c367ec89ec8e13159c1e04545937e15144eb470781661edc7be873f0a7a02cc32c8707002a24142b9848320f11c1e32b84d48cb31a6439f853d118518fe7da8adb1f8117ae7ce81b48baf164482d8bf8815702ac37345d3884e0fea239cf1f070300fc0a34377860a084c698433d8b7e174a174c9f5170206445d842e1921229242948a4285bf16542eb89f8839311341bc41c58c1211ca0bec59b204504960be812483833e84105416f86060a8431f86590c3e1c2438387850f220b8416f864f0cda19ac24d858703821c54421833d02de16cc01b820b0dce1b3427f81328383187c32c82a106061c243c8866b0c7e1e14327870705be07140e0838105c6190c38682e915d61d2411b81c906ee17ac27c871110ca22a434f88d090cb08443508efa8e231c4435088648e2325fc34f895483830c0c15081c08e131c24388888ea1232b6c06d87f4a11b05e40f98535037141f65548abd058e2a92837c4b71f0d06060c0906e871707d41c5507b83ee156283cc65709a53de6103803702163de283ac1830695066618981988c5f15bc2c0862e900f201c228897e9f0f16741d14399873216647c3506f82fa0092281c0130a0512462ca84910cca0b644fc506d81a210c2803c04707553fa60228093016d3e1e2e185829f0315c42ec4f7d8a6a1cfa387c18701750bb638782ec9ef712bc7c34f098122009275bc08d012610ba756c59b074d3a7625c81c29d33010c0d78eac87e316f41f84e938b2e41e26dfc6630b1a17326d0c459088a28521cfc1ed073d2ac604e8ab09957117406782830feb018c3fa4c4b9e0608b25f4cbe905ba0b1c6254c1b89fe21ca3fac5ab077d01be1e28b6080db01bc03687f4912f225c4d84be998320b2466e489789fe225a52ec595200d25b66eb8dbf081e2ef2069c0d305010a6e7c0829a927704f409f8a24926b034452e47fd8ace15ac8368c1b0906006c1df428b8ffa24ec404828b12ad20066ec84971b5908fe4b68be9049608fc65547fd90020a5c14687fc900324d414788009a83028c1414bd19ff200945128057050525164ac880b052e26123c3c5ad12891be611882431a8117ee2f182770df217ea2eac7870cd504c601b820d0baa04c2408c81113860a5c4ee49ab8aee26aa4cfc07b00a60164218496d9b1a2f44662454b933e41bc4d942eb92de16b44b641c3808e0e920e0c1c30382152a0e2c7210e3a1c3438881c505d534e67828d968e371c6c1bf413b80820ec209ac13b000a04d269bc24517f133562de901a93eb063c0c98c348ee30a244fa474b8ee21d2a65bcda9177e10246e04bff9c6a0f7472946b38b2a1aca15cc11b057128de0d78a36946b172451a4aeb861e2baa5fcc59111412b6e2d58ada97e30da47844185821a06125f4cd390466334a5e8c2371a61294e20c840117a124de149828d126d28fe6c78d81083e2eba446c88d14b128b65fc8a3f082210642008be891733a6452988b91459294e18f8323114522364468a5293b7192c3268ddc91730c7445c49d9802a006c03e487f90fe276c27289d889e3) (q (ReplayFast.packedGroup 6 0x307c6858413031a23b2151cac71742089614489051f663a5c3cb85c510ee33fc135815d044a090e19f82f907120cd2112c243048e0a2448287970b8a3ecc74b887702c23fe467f826b066e0a8c112869f0b0508962e2826b0d220e5c79782a9044a1c6445f80411cc638e42ff82d90d5a268a2c1c9051f663a5c43b8f690fc90a8e43b89051f663a5c0ae82e301b60e5c71583b31ed231dc6f482c502160a8c38186e50e8e3a3c2c184d2928714bc486489b9cae348c1658e8290ef028c7d9814e82c30a240b08283019e01fa0b0c16100fd21966878e3d05a2321a0fecc791a0e0b74748416183fa05847b487f500b2277c3db807d008200fc56186510e2607164de83dd03891fde3fb82d911791fde3fb8c230586304a3fbc2c105b633b2389c94309f621820b0c7f500b20a24100909101463a5c3cb89df0f6e01f401f815d0b5607f479787130dae03dc21785c709a6419c56186530c5a058479687f710bd1c4e0518e971e5e1fd414490910f2e073444d8f2083fb016438987f500fe277c3db886503fa1a3c54582890fea3a5c34780a302ba134c3cb909110ee226c34a87e491370bd43cd487780fe07d407b89450d771a3c19a41fd90ca1c4c0518e970fea01fc02c89df00fa010401f8cff0512424444d829310ee03fc2178f73192a07bc35d8fab03f921de051815d0fea1edc04b80f710ee184c3c488ab93a613ec43d487782ba2a14149815d09a61e6c17c88ab0526253c27d888b10f221dc43d85b107120d6c2e58e8c929f13ec43948ab938a1a6c7f0489b8e261fd402c8d1100fe277c3db89e690cb05641cb82890e26080484885ab01463a5c0ae84d30b061fd403f805913be1edc03e8041007e1a3c33b84c70eb521765ae89b08c2722ac2a345838c2616642c1471385123ecc14181d503a2033c4a780410e2a118c2e9c3d71401117622e86008513174c2a78aeb05122b0a131c69104c50a2657585d300b201f402089df15b61c4c38a885d10ca107c4c7869f1f2a0a2427c899890bb2bac56d823911360cd22e9caeb15b63f8434e86a110b9168e068845d01fd08e62d182390ba52c8e67f83fa964301647eb4713964208c43894b21974e091c5c8498f937e0a144c74aeb8d2e1a6c49841c597d20712563c05913bd217642e893091371a5434f815890bb218c47c45838b06171414042f585ea403a097c12b10ba04bc44d473f835e1cfa516cfb314592ace5cf89d2947715a4823496992d2110c4bf4a2d8ba209fa4b9c3091da225ca4a2cb9304863b423fbc7f71da111e623c885182ae134a418c61309051fe60fb80fe8fef059c64a47f38fee1fcc27287f8852b25144288295052620c2428c851052228e2515c9c9158e27b24ffcfb30ba127ee7fd887893eb3c1451d486792be41444334955990e126464048bf840601641cb803d1e1122be13885bf0432002412f482f882220ba1c0c11907012196432823d048e32e2432cd2b04623542417c4011d3520862a385430a0e13123c1c08901511dbe60f82c119d11c5638a8cb1047a342a38ac24704623512389c23d17410a1e3c18713050e0a14417471390420a444fd46f981a2032c1fd46ad9ca6104c5ec45d38b4632b411e8cf88b47091c37c43998e8602f20b0c6130731041e0b081070b6d0616247818488fb3d546ba442999220e921d0c5c50d690e566be82c5188d071638a8d0e824b415c3f34069895a2552007c00f083e35cc0e28d3d00d204942358cdc824b01a420f8419001e37cc2078df10dbe1d044328d5f205604920e2c069081e107c0078df1083207146f941fd87fa021c55941c5812e04961e88dee812f109c3fa408795621e5c1fc4069883e003c6fa4029812e10a41fc400f8842103c007808700520f4c03440298052314c25c8e1a810f0f44034c00f0832103c2108069010e01347078e9d18a1021e6268e9d1bf901a67038e9d189d013684184270de600440099041077d003e20c840f001e004c02680690de637fc70890831c1101a6210840f083201a40078013009a04942438031024e1bcc2ce81c5010e420c70a8ce30e2e07f2043c487010e337c38981fc838b00c40e28ce083fb19243048a5c824b1bcc09284ab1bf638348418e04824b0e54707404d83fa0494034804d0956121c01882dd07a2385c304838f8ede13fc52e41fd824a1634034804d09560e3c0078487081e3394670810d0c12132c04e847119761ab40fe85bf0aca168c674412580d2013425b83d11c4101462ce86f2809b10841e88e1a801f01a420c840f084204942b88051001e12ac7038e0f074211f2007c1250ae2103c026800f1c0a174c6fd83a187423c3a2e9c3d300a1003e02881250ad215c4034840f0842003c379801107a6021c1df84271c0e12dc70540879bfa12dc700400f80a20594086812500d2121c018840f0c1227cc2e98ce119be171c65d81fd010e003a2e9c5690ae21bcc67083a18022109c1df404d80a201a424384190842383c70684b7021a38540b289f319c5003e1c9804d0996003c3a2847080a301a421081250ad20e8425584b720022c8c02886f287434004592412580d2108409283a12002174c59284ab1645174e1d080690ba612ac210840f083227d470283fb084e0f4c6fd45d38842103c20c83a113ea381c1fd842708f90e860928419081e10841d08e071c1e) (ReplayFast.packedGroup 6 0xd6460b47b9a0da267a30bc7ab048a091c5bd42c9867e1e6a091c1230c2e4222152c2c905491ed625d8efe8f5f134c0ab81468f5b00fc79147ab99ae37741268b1a8f53076413b8f228e5703c4075879f03b1093e17f872b049e36623cfc19b1e450efe1bf83be8c73246c31c439f86c60e7a3aecf451e751d3e22c89668e5f3cf401990208e4b12e457f43a9896e0ea2390c0111f611c7601f81408e1715c47b246d18a26236a35bc595058e3792348c5ad0b6223822a4c54914b519be2c9872f202119a641f8521109518e6318890f0a26242a318c5150a5229422ecc59b0bb117e616e89b08bd7004483545db874a0e8c0088f408b0314941ba44ed89da13d445a457d945e0b74466457780261e7a2a4c443088a29ca271c525073d0a7e14f88c109c622ea14fc4e5053d147e2108daa89bf3c6c19741e99aea373c1638cce802f005c0f487bc89b32b7c7de8b0688ab11dc268401d988e30c41638c10802f007410080170e150e6e16989b0872f21fc26c888509be27821bfc06108a90c5630f83150cd63cfc1bf437b9cee102c743436784ca06da1b2c277036d0d6e04e85c704d10d6668482c919b5036606c802486af2b6c7b087f486ab11147a840ab81c600b40558d3686a7400c10443498002002c09b433b811e41da19cc5cb0cdd08962928224864f011c17bc1190966051a0c0c39b03010b9e1cd85ea85cb0e6c5e842a1873624ea142c39b1ec509de1cd8f9c82eb0e6c0ba427587363fba132c39b1f4d05561cd815484670e6c2ed40d3873618e2012c39b0049021e2e880d3010d084e1328cc283d308bc1008c9b0475078601b81df8c1619a20e5c20504020bf2061c56b0185072624c85f883330d443fb419580763a4a0b4c7eb0f69054601d8396829b0e6c13787b51449030e2b981de813307940cc402383c2030c0b487d90426072c0a887cb032a1f5c7e287250e9e07b404c856f0afa17643e681c90a3e14443e787d51e6605a404c858100463e3429d81790eba1a1425a81fa8187026434a81cb046609d43da837b040a080410187a90fb21f2c06185e3051e07a41c18d591a662a6438e83390d6e0b940a682fd0f8d09d6102820306921f22109c0990f6a0a3415041e18d2202620e5c0990d2a081410183490f920d4c3e5416982d20656349809882d73f1478b827682d305a4102820301320d243da820103961f243dd87d702d6078410982331a6609d414287c7032a0a8634a87ca850b0a843e24213840a080c1a4833a832b15243da837b040a08047e281950e49072e3da8205040602641a487c90fae1a543e587af06aa08cc2c0856f0afa15dc3d584fd0fba0b9c3e382a1129d05a604c8695040a080c1a487cb06aa357465f8023002e1f141628141064d054634a80998132081410182f70fbe05441098363068e05dc3dd415183960bdc3ef835b02a216042b787c50c620d64142415185fe080419487c70f8a1eac0a883611f9a079411983570e420b14368816904b50d6e06381ca86af1ed4100820306ae331a142c7b50402080c142435984661ed4102820104063c1c1638357997e09c465743278f6a08041018c35185e09c461442f781321f2a173c20504020ca417b42859b3e350c1388d6284671ed41028201040635746b882711a75072e04c87cb0f6a1ef414287b9013216042b7857d040215dc3ef87c9042634cc54c8cc704660dfc39281cb03ca1eb2109c3570f95072e3da837b040a08041018d331ab235c4109827506721f1c0cac195039502663da820500460804101801701320c9c3de87df04260b9c1b387bb06b21f141b28129028230a2173c7b5064e02643de8213040a08043e482e70f8a0a8469d43278f8e08141008f1b0f561f4419384eb0fb50c9e1028201064d0266102820306b61a6c1a487c70fbe1f143ed80990f911ee6102820306910d6e1028201064a0bda193c32705ed0d662c0856f0afa15dc3d6433b8f8a1f241ac87ba85cf1f143ef835b0f910b9619d82e505ce1e821a9c3530f890d3e1a7836a86af0d5c3e443558f760d543e447b59ff21f0a3a6ce8b1a060b1c6f3471983e614f40db470394aa29042208a6a8db712dc63f46cb94361164412407b808201ea356cf071b3d19a61638a5c8bf312742468ea485d3126424b84891d510a2e1748946850f0a1c14545cf976e368c20f8dc28b47178c3b4436786ce168a2bdc317064626c22bac6690e9915b60688432873715b41cd857b0ae915fe1f18e948af70e6c273869909d21ee21cdc39b0fa515d627487b48adb0e6c270857f0ada15ec2ba84fb0d95168e0bb83468b0707e42c885bd0db6083a0c4c597031111862f4842308cd11762de84070b9d022e045820a872f165c105423f847208fa151c21d10c50a4649b88bc851335e46ec82c719a1098e0e981cf0371094606d84328487071c0e181b6844b11342e585f882c3058434b822502c21a74561422582c2089412187f50d3a1a5c34f825108ba2ea440b4251852227ea121c225051205847d988630c021a74230422582c21a5c0b08263051221dc4828fb30f2e3a5c2e2815d19fe09ac121822504a2091c0b08289120a1e5c2e28cff04d624145638fb31d2e016403f807d19561ec4020834b05de33dc1ec8cf0844b0a240b08905158e016415182251a0a01fc03e8cab0b4607bc01f80411a3e))) (q (q (ReplayFast.packedGroup 6 0x36045d780351b1e163c03f80df13b229446628487041e1cbc3738d850d86000c0c381431866124c254818f1b2201a46c5430b861624924a6c03b1511252e02a805705f608fc4a64949a0fe1fe21aecd8f1b0e36341ae8d7e8ff7361c6c683cd1b050b9617287fa89db13b4521472d83ba08ac18e85dc8ccf1d3c45c8a590bdf363c6c385ef1b190c2e50e89b5061621e218fc035063d0e36019803717110d762f7835c842f199c10b838d19ae1cb466144a7987a129c6e7491f8d320952337c4f10cde0f74333415789aa133c0ab806890d309d43ee430790d2252c183895291bf07bc13244939b0230cc2498d8883b7076c4a448019002127424c8da6900b29146d4466f99a636a46ee8d7b0c1619ba14fc441053d1a46348891f0b66237a3a7c9db1b1a19246c84355900a25a440283550e9d2a2601a8b9490072584401845912bd29fe2d885ad12b1291e5128928948b34d411b8cc892bb291c4ae85af148929f62b38f8094ef00547c24a73898e1314299848494df2c84513492992522752535ca6b05ae0afc6294a6b9bd20b1463b4a659886334c1628d7a935736b46e28409178526a668c8e09058a3232272c9ad13521394439488f83ca223a173c02305cd236e13d88da88af26ac22b46318a4e18c219cc5190671030e2bc80c29413141c255856907fa007c2b584828f671ecc5044a5d8b86210a3f1c4950fc5223e2f1888e8ee30a4c3b84917944a35b2488ca251a291ef6291891712210ffe1ff87bd1b7610245dc495585ae0b64635493381ba076218cc319126524de24b8936917b22f44aa4a5b986e33241628d72926f127449b4a239b5a332416e8c368ccf36b46b98cc903c230da182c6671fed076e511830482db076c0b643c39b0636041e18d86913b330444e4a5585b20b0c6734a43948613ec4584a539b2e34041238e7e8ee7294c5e087731771294e5298da5083e3732529c419082636aa528cd81042e3312451cf211019227e48b891d0a562442182c8a3060a227a0bdc17b11d928ce597841f16750f9e03e805907cd245e296853114ed193e30f864e915322a42748a3290b7216c2748916922b13a4537490fa06e096a397c40f0e5d148e2a7891505c21484291890e9377091469345758aea0de2477c8ef15110c86190905c91cf26cc47389a0910726ec2a54213824e084a1afc35f1106272a3aec4070eb9026e04d83f884533c0c1144a41816202cc0124a3da0be272a51ac0b304ed1eee1b987bb06d928be4958ad3196d23de4a789ac82b7056c142425584aa23dc4424a258d3a1a5c7f64a1d863a0c1443a48e786c6239a47bc25520991496445852510f50d7e1b0835f11ed095627084fb1101092e50e824b1a0a09245a5424b849609545724a1d9c5633bc1268b2c94372d2c1e88b4087970f8c1e58e74942f2f742108e5e828700fc4ec8142924b249c42f83071249160e1c88582915b21ec4e884e513a513ae43d89d109d6275a154c5390d79089e11382a9004922760aa802503b2047c17e457f87d22c3a127c24f16110c8e51e889d079615fa18fc03916fd0c662bd831f06220c64456431f93620c8c18f8890942b00b47f9416b88022ff2064c0c902d5282e0aa833287cf33fc50443cf9d720f3c76083e716c50f3e1e683cf16f127de52989f693f729f42078de093c338b45e6841f1c491e163c28f1a933f366c58583e11b250ffe3de841307fe2eda4ccc27511f51a0e2ca8682931f0f8c6d4483f87a236ca2cbc0f10b2d199e41f866705a6325a4b3ca27065d251e0aa832c928b0554198493b835a22fa2cbc0eb1e3e034a2c9c5930b2e28d46974937917a3282453c09308650cee021833a816b00f405a455389c2229a142c0b1050902d605a8f2b103e154c3d248c78b3241223ffd08701791fbe3ff83010fdd05b6094816c825f1b5c07e86a108bd04ae095812f118d246e1bf83c0921715a437948db83a2236a476c0f501da076246dd0590ae2312a466c6a1144d006e00c801a91831e9403e48bf95ee3d3a437c86f09f6260a422cf55099d006e008801a8cd337dc1628c8484d715e413545138d2e0cba287c6690a1e144c42248399072110442043718d1e0cba1a1c34303420dc245ec49f0942126c75748bb9176320c56a83c9191122ee45d83e1078e2b3a45dcacd07aa31f245ac9b1112a13f450d483384ae218a413c833104d057e7e481a7033a057a232c0db08c921fe33c8158813f034c13a809e9097212c326864b1d1d18be3178e6d07a2399a317c3c507ba39d20b8c62f14ca39fc1e38e70827305c409c44578466115a43bc7f50de9212e71786491c55006e00d82e4835707540e881b8834706ac0d181d88d971b2c50e483f8cce3072412c79708c91fde168900c82bf057c0ec47eb9c5e0b7462c47c98f923a0a3f2c04501711f7e7958a0a8fbb07d407f47db85aa34223ecd08701711f5e3478158872b045c0124213872a084a3eac3d117691f4e73789ae8c470b4416a8cd6840f188c10347d1830214223e7c5bd20a91f3608d815e8ccf0b4416a8d228ccb199c3328ee8872b0b741ca41538b2a00dc0a947cb846613423c1c0330f051cd62de87348f930b74639460f8f9210fc30747c9942e114c50a47c789d229fa397c0890e5d1f162588f868f8703347e847bd976636942018da28f7707bc54243598522) (ReplayFast.packedGroup 6 0x50e61c836f1b71000e08f8021000601a60348493140d000e0018a07004201fc0a7845b1159030e53283dd14b5000e061811f0042000c03482e50926055a001c0c3023e2764088802100fe03dc07781430d36000c31f8fc11e5e07fc17a8f308007276448081db086e000a0a1c0c30ca20442061c111023e27643218143042601a40614213898a131c42185070429030e10980c314e622b20a1c1110ca61314263811f0c86008403f80f701de11dc34786990d36150c1968fb502ba124c54280690f36084a08fc1430223047c7d1811f022218cc349875a822328940108111042e13c408f807f08720ecc1b38330822313c408f8021144a01fc3ad845b08722b4c517822b022226ac16e8376823f08fc15a8a25004201fc11f811f042e3fb422d869314760fec034835514ca1a947c78a06842f0ddc388858f1b51047e10b8599098219fc0de828b0d2a0cd418c86911b19046e08f811b03b108fe51282fb00820ec41e18331076608fc4d8837710c224fc1878d8c87870bec59083f507860eca1fac9b10e9e0f0e466833485f70bec1e143b38766331461982dd1b210f0e19884c50e9e3d5400e89b086ef26c42d9878686ab32d44b085ad12c50bee010807f05f60d541b3c069092612a217dca5d05f60d56388831785f20f7451143118f3612fa0eec2d703b90bee08889ab045619f465b42e585ca2ecc28f8da685cb0b9420d841d17810b966eb841f1779089e18b831110f107761628d7080ef210c262857907ea1212034c0690b9d008651282270ba6010403b81dd05ca007c010809d10d210b2172c2e50ba601040ee87b10e050b9651282270ba601dc0ee844f164241b41fd41dd8ba6289403b8a770aee0104172407780ee174c590817d9b960f446d74143944a1f5a03bc227144a0ddc2e9804103ba05f403b81430d423dcc3ee843b0df21c2c2d74143944a089c1bb85d3008207740be80771292289411383770ba62c8402081dd02fa01dc8368a25044e0ddc2e9804103ba05f403b85d11e62050a03bc07700ae08e451683c30d420a1a0bec5d3008205f417d87b10c4617642e9804105f61ec43118b2120da170a17dc1dd0ba60104512857714ee0b920bec1dd144a05f41b3817d07fe291c0ee417d83ba174c0208377044e289403b8057047205f4788896083bb174c0208377144a0d5417d87b10bf2188c31b869b087617742bd81dc8c6f2c84836872c8bf301045d78cc5082e10646c58d8f04361b6c61986530e9e17e46c843558ba6010459082fb0f62188c83683548c4707dc460435586aa170c2ecc69b1565170e512872c86ab174c59083770ff50c1e2e185d885f7174c0208b2106ee289403b805700a608fc3fd82fb0d4210c41aa42fb8ba60ddc590804100ee015c11f805300aa28944a582fb08620c1c4a084450fdd05f60be869310050d9e350894883e31c740f8836717f5171e30a86368b5f08fc2ee444f8b8e10b221bccc518660b146b7437786ee089c512807f0f62195c21b844f164240042b4906d164510de35081f50dae10da227c323144a0ddc19a81610fae1dca1bbc07f06ee195c3d881f50dae2894350843c87ff195c3d881f50dae0ffa1b3c19d06cd10ee06887dc8873283c4ae82f887ff28944e64377866a28941ff81610d320ddc7e5843c885b3cc449843ff866a0cb41ff8b211f6a247a1ffc3350d321944196807f193633fc4ec87b10cae0a7c19a868f00fe195c3d88227144a10f481384f11042131c458890905c2283c0948c408427084c337894d14b5084e27882128787201c227844d10110ece3118c1105a6311a1b7c2dd19950d764148da1104d0c265f0885e8037006c49842fd85860b6467142f98876334a14fc3b30b5e0bf2113c07f053e1fe435080cf044e28944984227885a01fc14f86990d420cd434987f9019e032c3d881f70f4a048432b8a2507862c84020835d044e0bec18487fa844f08047fe822705f10d7619a836f06320d721e1c42d080601fc14f86990d420cd4349907b0f6e195c51283ff117218cc25683c309a6053a216ca25203e0a7e14f869b053e1a3c333879d00fe195c2e98b2109aa10b45128931019e03fc3dd81ef12521394237835f13ea294c4f38439110d1e76333840300fe195c2e98b2109aa22b2381c1f51181199e49585d38ba60d5a2d7c03f11be11b21abc357131e36921abc3d707ba372a14fc357053e05842d745d382c20c8a2d7cac3144e0cc411c43ff866a199a14fc3ff0b5e1e742d7807f07fe2c842168657144a135414f45af82760ffa1abc07f0cae0d5c36343ff87fe01fc51285af0e06219c2e988048e072b6c5138ffc8b5f3dcc7b083351172361c6c685dd0e0616bc446479d94de219c198823e8cfb0b7480a443b98860b746ee42178cfa231a109c79d042e0076109801c880710ec49c8403178124e620c8401176d10ee5dc8dbb081e3732201c4031b8510e621c8a5e853f2be468b8a0112720a7c21d85af14cd24e65df84031b8124964928e39078a390a492c3d107ba38c21c6c03b07191dc62d98a7f14711d2e53f89568e5f1a247b645e789aa09522c7cbbf083e376a254ca271f6a1edc46183f90a66131a249c42720822412115cb9519921024666406980d2179c5e04069880e01a20a1c74b0bba08ac3b88439127101a62078bb2806b1e5c7bf82508007)) (q (ReplayFast.packedGroup 6 0x18e65b78c0501c6373a318c6310c72243448e8519123119fe326838b136117ae3e185ea847b08f445746318c6219fa32dc1d511b50e561028394813f01d404f41cd839a1e7a18ac3610629116632d845910711f364e5881913dd1f26166846d056d1efe3de819303222e122a4c3d51691116622c8548890b09dc0dd413d827e04f401241b9837205cc0bc84848f7b3164714818f17990b9e0f982e6806b094483a80348f7309fc40747b390261ec64f3829713891e7647489a087f727fc1ad4309866a0d62161c2c319850b3e1fd88b4859b0c243ce82cd0fb6305a166c2cf059a308a184c30912aa33f416d8c1487170e2c44d82cf05a63402174c2e905c11936326882c8717226c1c58cf68c9b192c3268ee68f3b0b4416582d318f51e6e42589b08e37046c156467f920619fa293c3a7074614f40de45118d121c6a1f2c3e307ca2d2a130c2610a22149c47e4787954a2a8c16e8abc80f7015c03d44a7894e37223b9c6090c1635da3b8c02b114918fe78e8bbe8a1f143c31f475199a60b1c6bd411982321f2a3a6d0890ae62e923a5c1a7033a1e92396c7211f751cae00a8f988e230354218470b99a206246d3447399060b146fa41b588e606d2381c25700051be602c881e8d470e2435146db819e1e5c4884071805a01c22d9c5b3206d1b461ef8e9a8d230f1c58f40d79a82035c06d83bc88870694221467f94ae146c541467d81da3f4a339c9ff1fb519be30b8d2d0fd22bd2333cc4b04b5195e0c7819318ed18fe420884f0a2e212231bc253048e2bba315c325121d1896129824715cd188e0fb881a84a31e5c5588250805f00bc01c8abe8aef28642bb892c8bf3096c19490368bbb33246d4824d16191766177904485830b040ee8cc28ba73d3c08ac82b0226045447645cf81463c8481b45c39e060bcc49945b38f2e1fd413f45af843a096a2c7c25b0652312a2bdc25b066915de09e813f133115764e38ccf1b9609345894553829a0a02297ccd11baa093458a452d8a5a14bc1ee83e916a514be2968e9f07be2daa06cc85b09f6138442c40d581aa036217ec2fd149d14b61f283d707c62d5a28fc013202d13c6349846889df3f744c342e985d214bc296896485d3238c29588d683930ba40e443338666122e790830c83930724757848b1dd90e160f285e307090b863de82e0861f0c3c3a642fd85fa29c2187ca551a520afc70e430b86160c3c69182db18390c6e204841f1da50c0e0d287d886030c0c180831b137113b6291894314ad13761bf81d9077e035401244d193ae274426e89ce89830eec1de8571210112fe43d84ff13ad12a604688a6860721d4444830310e5124e5198aaa83a3074415081b6886f10dc249841d083e3972249cbdb08362f5a227c7cd201d110e09e819b06fe0092220c5290da110ee45484fb0aa510e684380b6886f38ec71b8421179d0ffe59e82dd15910fee4d884ef09ee22621acc3590d32093c82143f5881e39221f3c11b05610f0e1f48b5087630f046a088d2875f18ac2ae862487170b64713436f896e0e8a1b3cf211d2e133a1acc24f17bd0d061e88b3086131fac677422782360aca0abc157044e0c2218ec93711790c6670882c51a3d0af61eb82bc86232e2c1628bc6861f0b64423430b8f92340208fc11f0616213c2228a688617110422c883c85f7303c5108ba28137060404d423985e20d040ec419983320d620beca6b1a09006e674900b1a49000e00189df00aa01fc01e872b02fa08e434d8a250006006c4ef417d84721a6400189df00b201fc0798a25007a1ee421e817c847308e400189df00b200f467f86a10f6508e6001803d07620bec18583350472000c29c807f144a277c02a805901e613544b9800313be015401e83b10f7d0c2e03f800313be0164079832285f7000c4ef8055007a0ec417d8ff50f7e0ccc14f42fb80fe000c4ef805901e622da17aca2510c624c214fc3b30e9e26c20f8c5671f11047e4298a87088629b203bca2502b1008633981588007000c0b08077023e00847eb832700aa1a84268819f8d362032010c11f00ee00fc010807f193633fc4ec83b101de03dc0f882650e3a051c0cf81770d360cc444e83af062108fe78f81468457080417987a8823f000c03b803f023e01f203bc22b0d4201dc7eb8055000605842f3422b80ee3f5c001811f944a006a03bc11f00ee08ac34c86930c6508ae08f86a1023e01dc10b865309e5085e34c8334823f29d403bc11f0d32000c08f80770d36085c0b0830b1249085e00181611f6a095203bc11f0d36276467f800302c20cb47da8a25023e008403f80ef08be10cc3288076842b1dc43a5411f823e000c0b08fed0d420c64492411f8662000c0b08fb5022304444f188888223139c27f8880800733fc00189d900fe044464d811f03e31c741c581b103e1047e001803f13b2051c03e80590222047c32984bd140d047e088800313b21c74010807f01ee00fc03e8a2506322ebc6c687a5033e362c1aa841d084236044958d8e8223000c01f8c9b02221a8434d83e68223000c4ec871d004201fc07780f7007e01f402a8a85028e326c1968cc1053e0ebc1d6879b033e15ac80084be80d30ad4329400380062c840888fd700aa135448f4003823e000c010821500d213b210ac6990221084e3a8857912a1076e34d832c82af2684439831d1245) (ReplayFast.packedGroup 6 0x32434d80350d3203ec0df434388ee18c20dfc68f06be2324011872101020c9c02384b90de605043e8856708f218c41e0854881f7220406440cd868622640f28a0c81933fb4512901f09e63fb435080c9068e00d407d80230aee096c3fa80cd0d261892066c7210a060d2a064c347120e286401a825b04020324066834d11f5032612d8347006a0da434980c9069e06fc2d7835b0cf61e2455941bf865e196c0df434f8a060e2419785af04d215a41d340c9868e096c50c80c9064a0bbc1a74369868e0dcc7a9862b120e22c21a6c0cb02790d2e483804709aa0e5440c8896868f0d2c1a38035117e02c40f7833b00461b4c2f586d7027a071c43b825a86970d1c0118035008603b407a85d3039a0764058815504660cbc350880c868f24ec01a42e3944a214c094889c859f29ec46841fb823a13ec44e411d938a3f944f340bf83ee034422d8100806b00d407e8035017e047434980b303de08bc512825b1f4a1b4c53081010d2a080436b8275020a0b8c0fd853f0d1e2894434825b0fb60b3a171c6950d26061c0d983690bb21c5c00e860f1b9e129c61e8683199d066638486f2823b02fc0f7803504b6298408e8667206e159c1a6411d823a00d405f81ef14c21b4c7d2825b144a0c94177819905c602541a3854a823b00d405f81ef14c2096c512815906960ca42fc811d069b051437a434b817e06cc01a8a2520f61a8a05fc0bf0d1e0d3405f8035144a096c7d2869519b20cbc1a581990f3a0b8a1a6c0bf0d1e096c01a8fa5017e2894064832505de08741a7809106b63dd434980bd0e2e011435e40c987120cba05fc03506d6111c0648325017e3d6412d8fa5208a196c1a640c9888e0dac01a825b05de032466c444787120dca1b5c03506d6111c01a835f144a096c171832f01931a642968a250efe01147ba80bd073202440644447806a0dcc1b5c69b017e1a84369862b0d8d0b8e1718199045e16bc3e98d71161630d46cf8771198d0d161b5834486e32bc40b28c1e86d7111c22489e6868b274c22989d484a312ac1d542218cee056201ac03504a208841a28329064a22da1a2ca2502b21a541b8434383ce07b4448426185de0f9a128c035144a407a110c035144a21fa10fc9ad1342268c2c089b2831713f40814035806a060e34d817f8d423fb208ec5670b3e2e5c62540c196022bc45b38ad50c7a2dea01ac0350d3200d406080f504b60804197884d044223b48438a35065e16bc12d8cd908b61fd405e80450316280a06bc82907a215fa01ac0c101ea03b412d8201023a087c194868f006a018c2fc80d70e860a141af80bd008a232201ac68f01ea03b412d8a2508be19f412880b302fe1e5c0c1803482ff024c100835b02fe179c822823303321392128c35f0efe2322064c21102fe411444181990fa6032210fc11d116d060e1a2871b0fd63c0c227411d818203d4076825b0402047403180a3050a0dcc34780c101ea047412d80a300c603b4100828506e60dac1978cd905c621342d7887511da19ec3ed86410306098208ec0c101ea03b412d820112ce153410f8f310d1e0dcc7b78343122e2904128811d0a11153607a80ed0d1e0dcc3dd81a1109a163c2b885730d1e153450887988bf7266c4e5828d13dd0306454825b086a22940fb845b01f2206c3fa80c10d3208445128cd90332062c2fd48a59152096c50c892d120e22dc347835f0bce028c04b850b0c2618c445248b784b633640cc885c916b17c414e48b189aa0442454c8a91162033c47d836b067e3cc2458c8a904b6336434c825b115233642fc88af920e179a454c907115222c406788ae916322a42fc86990316007447b48af8d1e1eea064c9a1131626bc4d680c9134922a612d8211086a289419785af115207dc22d80f90fea03040c587db0bf726c44c585fb135d062e512818b0fa522a643a87db10b921d651287d310ea26f42f8857c90a7214c475488d944a2232453c6930d1e1d6a452ce8707d22d22421c843186d22765129012913726fc5bb89d491272aa40078b28911b270c4ee8863051a264a440c69b0d1e0dca43aca25151521a63e9843d06151c5e3e9843d0e2d199e7d2866690c3122424c8edc812b0d2c04a485b8b223d0c5fc485993ea34e2312c35f1191177631285dc87e31ccc04483f085d728c4175442d944a10b2429c8e511e515f62be8e231a5e0b1465345938b263432427c20100c600922a4ce730a923a1a064c5e3019121262ce9006908f0ee47da4345868a1c6a422c2d72019210e62183e115890d7e1af88e68edf106c0c4417d94d61dbc0be48419342248c14989ae86370c6c2078e9a907b27ec526479f944a28a229bc5890a6d18de31b879e80cb0bbc03248398b1616242c38d2e905b2ca457982c716f920a658b83d31b69206640c882b07a620a228dcef9058e387a130c2610a3520ae8178b7a9053344c76182c71bfd20661e883e910322c7c1638b64904f349c77a82c71c352086512908490330fa457448178d32150a404ca1b07d2201e1e98e748a3723fc50f851b1425200e4bf895f0b96260a3fdc51d0a5225e23f7c411157518963128aec8fd73ed442245c18b8222523f4c2bf18611f76449880e8fb31f6440b47db99b200723eccac113d91d4632487508f87149444241dd986a077466343038176010c18140dd811a03723cfc9bb16e5))))) (q (q (q (ReplayFast.packedGroup 6 0x321c1ee8ca487df03cc118435b81e60da215bc42712090a5e15b8ad9052e2e3c1ad80f30fbd0e86079839180823e4a14bc29706b7325c1f18ca4852f0adc56c8c23006632942c5892b194e0d6c5fc86df0dce1b8c39986c30ec60a5c64583d119490d6e15b829d15b10226207808917f21cd42de840f0666147442d42cd92561802003c7610eca1ccc374800707690ade1f48ca4814f037c053429d845e000a14bc04d0f46323a13cc4271d9109ce2078ec684e31a747f64231903e40cc0298055034508663af87670a6d08460de84e48173010c05c4209835e1a12101c81f00ae0cf2100c7eb0901070606784a6832b01147a6415181920cd20a5c0c904b9043e0b287e2813b0b344d8408593ee39541fa8bd280fb18242ef406388d6192436c40098b2a00b4169824904190006710857f1afa018c69f8ced0002382c00486df032a37e40268a4880130004705808519da01f4711859100c634fc11887410dd61cf40878e01009a40ac2138df91ac200ec2df875304be2f2c004800d1ece070428084c10ac2132423a8e190a0e387424b876e80030214676807d1c46018c69f8231013a2f2c00084071bf20114710814b0dbe1b8c37586ff04320fbc45a80491656037c03c414b80fa388c00084071bf2102c70e8ced0b22018c69f823117923a7462b4001810a33b403e8e230b22018c69f82310296082c0008e2119aa3cd410c414b80fa388c371876319aa3882054c0f30df1027603e8e2319da16440318d3f046200cc5fc86df0dce1b8c39986c30ec61e8a042cced00fa388c2c880631a7e08c40428bcb001e2fe437386e30d861d8c04e8e0b0f9e1e0a04ec0631a7e09c46b0902b149102160318d3f04e23584137808506b6382a042c07d1c4638842f880631a7e16941388d6104e633b42c8823103f22a7454d83910b7a02146fc809d0dbe1b8c37086dd0ec61aac66a85cd0b6a102c32a863b1c3a1d5c3aa81c71d3a18443c8848718ae043433684ff10890276048820319da01f4711859100c634fc11880e517922cac62b8fa30c06073409e40858b221d740ca407d80fa37e471083e10abd01f629c8bcb013a183c6fc8ead00c634fc4958b2b19da315c0b2804b0b163882031ce211afa018c2f88e2300fa02145e5809d81c6157a042cd7d1c42018c2fa8e150be2388c03e8297051e17a406f808502b21a543498825131902161d080bb17e20562031ce2109e6018c711807d1afa24ac59580e30bb1018e0428e2100c638041ea8b2b008201f406f86ae80c7388403183e91655018e042806300fa037c7a5408599da35f471082470b1637e40a886e30ec611741e38e0b1c0238841ec80971c2901f66768d7d1c42091c2c586251656190471185f100fa37e40a886e30ec6117470583c71c0202740b0407d9c4235f43208e230c4a2cac02b821119da2a7454d804100fa095c6f1814b010a3ca45e540858be2091c2c5803308d6003c36084c70bae1b9c37186470b7216ec36186ff0d1a02a445a86fb010a09e20a5ce211c2a052c705809d079a380204ec6251656095c7108d7d0c82388c2f8805719da091c2c582010b560f0479790370b6609bc04e829d0dfa1b84235820917922f2c15b8c570b2e18320a5c6411c4633b46be8e21048e10040a583cd0ec21d9470087330dd21fd41da8423000d1906312855f8abe2caa312c3e91c41183e1ee8e208abf157c71045d98a722f2a2bfc3e31c29157e49584f387ba37e20e6c72100a600440e681a50f49131e5fc85d70dc2157c825443791de10da19ec2590005056e011815b1e190cce019902d11410c76019802d154d088680c86c5067905ce34783730c4902ce05985ff203d02ce2ec85ff044217fc81880b302e617fc2cc80c90fae0cd2059c1730166166c2cc856b01ee03bc00187ad098e13cc19483e7063a15fa0b9c0b30b361664329857701ee03bc3d684c709e502ce2ff8159016613c42b7860f0166196c27881ef0cf206ea059c64109e217fc2cc856f02b203cc05980b10aee05cc19d868f01e6032450588ec82e713c407985770bfe0564349865b0c82166c2cc856f0ad6131c01a866702f205cc241868f0665199e05880b3128e23b232dc5ff02b214fc45346418bfe40c2307ca1902ea000a2ecc5ff08d113c62ec85ff09e117662ff81588ba7000c3578258853f194c14f459f9b260f746cd457f838a269a2bbc25d06b115c67aa8ff11f7d153634b880e8a9713cc34c8a7488c7118c2ac451588be118e34e846288bf289422f44e590aa145427241398c16042c09c454988b641b228ac4ff0d3223d2272c4fb11e1135600180fc894f000c08041f58d421a6c561412f944a00fc0218a1903ea241c097426b855a0abc00f826a863f0e3418f4453944a10f2227c59504121b943b386271ffe1824706430186022172223cdad0312335a220c44111ba260c4b884770ff5110622085290a2a25dc23b897c88832364471847708810e6683084ff20790e5602c8fba80df0f741ef806e86970d2c58b436b9af62c1c1268cc286d3407c234434f808a0e621a5c165188503ee0d685d2819303241a5852c81930d2c07e80c901f60d2c0f7832914c2199c2b38144869703ec064869903de0d2c3cf434d93ce2654081888e869703ec0f78035008603b40e680b1035a3c7c0118347804a06fe781825a81f7) (q (ReplayFast.packedGroup 6 0x3062de85470a82197428085cd08c20fca05fcc8309423a7c0798c83017e18243058ea71bea02ec64182dd036605247368663136502fe01b907303664194736405d82d6101c20080491d3e05ec00d81af022a1c742c881af022a3bfc2578ea70c12121c5ab802d0bba082c37287670f1a03ec736404982d610040bd902500923b9c00d8591038e12e42558c93071e3b6a025c0911e8d01260bd801b0b2201248128e9d038e0a5c2558eef204a0fbc5bd8165021a123c02e8e630096051202ec2d104924032025c56b021a049c81283ef16f6017406f80f501da185c806804b0e0a09846a9405d821a0fbc812805d108a2a4c747405da04a185a024c17b07de02fc250801b05ba16440bd816b0b7a012402e87470dce1b9437186cd0ece1d8c07086b70b9a030406f810f02ca0d2450a824501ad038625080e701c2078408740e18cbe128416e87470dce1b3408386df0e0200dc32586450c3603842c140e787a6071c2558ebc81c32d845478a8d021e169c2d4877505da0a92060c16b0802006c0bd80bf0092017406084a105ba1d1c37386cd0dca1d9c2c885cb0bda18a435b86070c0a03840b2810e81c3041c01b8349026e04240878245142a0f4c07080e715422a7c3d0410f96e22c9c255820081831d1c37187630dca1d9c250810f008a40942de81a30f1a36fc303860506960b743a384a10dce1b3409a8187016e024410383d3151e2a342d180c0840f2a8454f8d670ed2178c31e41a389420b743a386e70d9a02ec5498187169601860b2813480bb077c00d4049817e006c16e804502f616440a281c70ace12ac10380a30782012400c805d00c20e3c5b88d4f0346059411a80b701be2852103c17b038e12ac05f90250036164479081df16e2059410380df02963a5c0258d4e840f059425082dd055e00dc79b8a931d09077e2c8838e817f006c2c8817b021e40941038145038e15ac24384ab19320fbc56a80bf09923c840ef820d1e722a4c63b420d8c121b7c39e900b08e2314c08282b083bf2b5401680df01ea03b40a58e971856012c27f81df07ce314a05fcad5028a159c022902501460f041dd8c2b003201740308235034602dc0a580bf08dd081e0bd810f040e0fbc56a420782f6423c087c045021d05ee0b5840b0036100476f84071d56103c60480450b2205ec39c8ef5039a2dcc07d837b1e720b6433186e50ece147417b8eea82f705ac203840b1d56103c60481c702d6102c2078c09080e3aac0bd8ff51de905ee243816b081632742078c09080e3aac2008edf02f605945b980f30722207c28a805380a610ca0bdc16b0816327400d82dd006e103c60484011dbe16440bd80f3053a083437386cd026a061c819417b82d6102c00d840f18122dcc0bd859105ba081c01b820d055f1b9c366870f0269081e06f82071ba905ee1228dd48037006c0b5840b1a4d006e0b584070036342a0a4c53f0a76208a00dc16b0802347c0b5840f1742006c1f78af0803705ac2078ba1008a006c087c4b9035e04540a4401b82d6307c033840f1742409418d85670b0a15ac696837109420f4c68981c7095634940868609021e40e428b87930c861b2416d873d0992006a087d0251a5a071c2558d250c120434250802b00ce043c16d84c91e4211c43a286cf0266061c15882af142205ec83442db808a06641dd806100ba068c65480bf1019043e0e384ab1a4a4094696802b008a190c08782db1a0a06cc78985210332246c07a8ca88a4321443944517894240e46748627021640fa18dc40f028a2e820b5c16b17fa108476785c90636145c25c80470e723e447d18aff1daa161468c8b671cee198c79c82d90dca1d9c28e90091d99147624689f88a2f17240b58bfd063610847678c8d1a32164428b8ecd09563e8c5b3816520de3b5425082dd1129145e21484b71daa0e3e0c2874682d705ac1c78e9b08363b3c1ef823116cd05ae0b58ec701e62d9c1c786d08a1f0d2450a438f82d63b1c1c78c8d1a32071c2598ecd09723b3c25e8ed50a1e2d9c0e6c0f3039a3eea287c02d01f639dc79b900309210e3e68c81c7071e143c76781870a2e3fd476a4517890e198416e87470dce1b943668767026a13fc1d7450f830e409425581b31daa3b3473b86630d6634621c7cd1902d63b1c1c7907316cd0e3e7fa8ed505ba16440e3848702ca02ec06f8dc1040f091450a800b040d05ae417843502d60e3c0e344f38956071a0c2c6e50ece1b9c01b82dd0c12061403e438f880220bc20a8ecf204a3b542558ecd0c1212e464684871a320b7401b838e84e728947ea416b84e610640b5427384e63002044c5910111137e1948002863f0e7418f40b3944a02ca260c58f04b9129e315825c8887010c22144858bf20972142c1ef05091206011848488bb1c5440243b1828a149a160c35105810c2e02384b31f1509a619785af066902ce80f80b281ff032419640b382b2129c34a80b30fae0cba059c5c508ba02cc2408159094e1a5426090591f8e000c12b83fb14fa03fc133c42f08a503fe00184c120b203fc0f782690a060ca412b8a270762099c18588f6898320cc00144a788ba194c7f6448181662e6c2cd852c816702cc5cd426784ce137a23ac7bf0f7a2f5c0c68c6488bb16645cd445998da0f6463b444585ba3aca08fc459023e148428b850f14c6111454043f5852e) (ReplayFast.packedGroup 6 0xdfc1de416b850a23ea0afc88d140d052e3c4807a81f308fc01f804301f105261628f78827316447a1820a826f0a044074135858a0002099c13309ea2452099c8cb09b62312098cfc308ee2702073c4a501cd048e16983f4822b0a2c272410f949616d2085c5970005031632880c880f722ac34c84be80db14a41cf401581de0482008c28b04210016002800b09e2376a002c0111bb6042c6d48cd3020e08bc03d824f002a310c1d38e9d0ace14bc02f84210606001200ac10b1b52041c117807b0022376c66980151baa004c8378dd103be1eaa00ac12719a6042c6d48107045e01ec58b802d049e00440628ddb084200147f481c71fea061c24387ab05f2198415381391ba2048c6bd4011821636a4495859b049e2c5c1d3859b020e08bc3798011002a1d34532806c82170e741178003140500260048c428213127424f83f4820f08bc001823a81db194431940e198ee03841f48aca81c3041c0768c6d01c20e4207dc7410dd608f2073c4a307e9038607080fb144a039c63c810918e61064200841508b20d145c38c7118ea3e8c29e877e821331dc0738c7901e62e1c20f840f18da31c4026810787a231ba07dca2513aa30d40738c790be231da070c0e1159503b61ee8c7681cf31dc0708acb12560f7463640e187d231da069c04708d9032e0198591044103162c8858b1bb501f6372876700f9030624b8188816f013c27240ad8196000c06380d281170f446db407196ea0fa4779404f809e31e45c68193193d0196056813280c32894435405d881e3cea027c04f03220634605404f97ce063c744404b82ca2c2a024cecb1dd2103c602403d9716327432b84e4806b154452b402987d22b12004c009004f0f7461b400998220024117824d046e2b1409d8c248013009c2cd8c451822002462083d107d230e4562804d187602241d08b808013166c6228c110ad600241d28429038e005461f8b811412120c5fc8c3b0a021b7c20783f080130024013c3e31879002600483d1187100262ce858507ea12ac61f8609090e19240048627076600741c98c1103f2166c622856b009a30ec2de8027184a169436e86df17f22e041f483ef1589009e0518851211100262ce83f5095630fc3048393182207e42cd8c450b0a1e043b386e917f22e041e88c39009a30ec1f785bd158a159400485a11e7216946198c31186a30947b480351525006600684210032009c8378ebe804f002c006841900321084026906f1dbd0066006800b0842106401e8027003200a474e8ebe8053013474e8ede804f1064210800b005201240ef80268093012c0268b611d7e012475e404b9dbe3b6c5b580499412010412840298052108400584a102ca012c0268ebf1d7a141c25580491a25012e20c842100163b7c76d85070956347c024c82313e6042c007403d9dce01347614029892a043420c800b02ca27cc013cd1f009a344a00ccc93009a3222006cba1001600146008415181200346038013941212ac1d58013002a084a006c005180210546048027001a077c5c5400d800a300420a8e9d18110016005804d001a2e2c0238739181a001416382d305b22f1c5ec8be5040a1fac01e84b9096601242bc856b2002006423d85710fa2074c0ea80648033045c102802907fa00640a081a702be0bc43d44049822e3c5478983ad0a1200a40a081a7047100f639c8c0d058e2f1c00dc117008e051a002c04d17ee006c39c8c0d0386164424384b90966302460386610c1214743bb87810e7a1ba42388005041d006e26484cb180e12cc7c1856b200d0036005804d17ee006c7d1800c8037002c0268bf7086a164454a8a97090e006c60682dd0e8e1b7c37286e30e821a9c3b38763007a301c2558c090cc21e3c1d785630ac2181c302864b0b9a2f645df85ed0eb21cec02783d30092012c55c404f87d6108c7ab84250ba2031412f8baa8097013c0018257174d012627383b6807b16440c2401b8b3a4004006c3d31571002e0b58407081e002c5f7817b003616442de800d1d3a2e2a006c00d004f41bc606400d85ba1d1c0c286df0dce301c39986cd09563e8c55c8793001a042c5e388230a020fcc21183d30bb62fda005c16b080e006c0bd804908023a7c0058015004e010c641804b007a2b845ab404b8b220b7416b82c505a23acc7368df51c7218540ff89011e260cfc1788d6511da01c2005c16b080e10040248e9f02f6006c2c8805d1d66002c0308c83006e0b5c16282d11cda37d471c804b0c2a359403880f501da089c11c83e680e318540d9906903fe422419b845d011501860d78070801705ac203804908023a7c0bd83ef02d6101c024805d1d66100474f817b001601846418071822a1ed2030c00b003605ac203804900ba3acc2008e9f02f601c42c88b57005a083c37187630dce1b3436f873302ca16dc0868ea7095a018406f85dd0a1d01c6243854a80c302dc834808320a603042ab8439099a3f7a005c01b0b2205ac203804916ae00b4107805d08023a7c0bd81af190636a47598b570dce1b340308487030e1afc1228165091e04c4753800b020a01c441880df0a6a1d6c05fc69708d101860c3806080bb05ac2038049080205ec00d805d19060b7405f8b57094203840c381b31cda3ce437386cd00c103860b584070802006c0bd804900ba02fc64182dd0c3202ec0a585dd1245))) (q (ReplayFast.packedGroup 6 0xc0638075003e02b438e809f0ff203840578085017b045402781931e620b8a042c2010a6618bc48583f6803f1a84349808706e608d400f80eb017a02140778533010204aa075c087011e08d4350869306e613941af81f7144a41ec07787ad01c2013c23a818f0576064a042c08f0f6e0fe411a86a10d26021c1b9835f144a02f40778859102e27544778084817b1a84349808706e60d7c04787b703ee000c03a81d908ae05243174087811e000c063807300ea0484077808701f215540e840878d261a840fb808f0006031c0ba812101de03ac1b683370f6e08d40398075144a121c29e86990e3202f404f8799010e1f442b883271f5a097a043c235000601d4512808707ee242c12f40eb836a14f40dd40bd8a7a3ee2047c6930d42000c06381f700e603ac13d808f0a7a2904153811b0f31023e079827b0d321a4c35081f7000601d41af8373117e02f43ff808f0fc20adc0b8817b099a0efc0f884c4856f0dcc0a4c6f30b3a052213dc0eb01e61a4c350823501f209e41b9812a84f303cc090412b944a0d7c0708859025508d651281b6831f03bc07980f70236379c0c78bc48183015c06087390ca640042b383271e963fb437684cf0221069e27d8812833b06740d381d8805f00ec0174039807200dc5af41318a6604c2113c8cf09c22352110c4fb0239003620c800c841f002c77941f985ae0b641fa41d183de0d920e3d0010ace40a20a4c65306be1f243cd40fb90c23b642468ee280933ba46028ee70c02244c2f8807b009219642108ee300263b7407d863901fa205207dcc0500663b9c1da86e70d9a01041d28e9d090e0fd407d8e57060a179207dc1c70c02373c77485f1180a2fe436f803307a23aec02c8b2104ae353407d85a51ad6043c27384f909fe05241fa8fbb097241ec4684149980a3ba45fc86df0e7a1b9c2c88033029200040328ee309563b7408684710dee158c74185d7067e19cc02440658d861b340c7842100c9071e1f48b6e821f091c2c5810e838b07540e8410589563e8a060c105056a0302082c0a3038a041402681c6838b18640e24105820a24ac0518fa3095640042c2807b03f200dc16e820f0dbe1b9c37181850e661b0c3b18bd51cb61e8c72541f999f633d42078b98838f40047d184ab0b0a071c67983d119f1071e01b82dd041e061472083d11cb10716800856f020a010432981a301ee000c03983651fda1a8434984e506e611d20d1c0410ba503060d18b3d12563994060807b142e041607982028183028c0828e6503462cf409d80c107de2f72060ccfd1cc6162c01b8bf90dbe1b9c37187330d861d8c0e287a3018104ee117813b020d07161e88e6283470fa473141059cc624ac1f48b3c818339440268e46814703040d18c5b014641bc1fa40a3838a31a4060810518c2068c62d8c6704422e1427980a2838b089c56483e918cd068e0d18c69044e07120d1c1a3038b0f7c56441a383c22e140828c6107de03060d18b8518ca30546198c67048e071462d841d018107160d18b8518ca071c0d18b8518ce319403d840d038a317a0e3c20d18d107161138ac9020a318402682ec8347068c62d8c65020a31840e2807b080a317c13c8c5d044e0f2456441c598ca068c62d820718d1068e63281c518be14e40d18c68838b0414630804d18ba0f4463341b784760562082cc67086a0712051c61918d2028c5648fa307de130a051c3f507aa317460a80a30dbe0392051cc1503f2013462f85bd038e121c6318609072601142c3873d0dba169461380a3099211c408281b6844f24ac62d8c67044e0f64630422798ce289403d892b18b629f41ad8b850812317c15b83c718b90886633807b081e107c20c8c5f18b6318402683d118b907161f18c6081ff18841fa40f581fe1a8407a40ff81ea1a6c7f640f580060d6419a82f7144a000c07a882103ee0bd411a80ff01ea0bdc001882103ee22ba07fce9709f6088207ac2f700060d6421680ff0d6a15a4328822701ea05140e2422785ee000c5128227126103fe17b8003144a24c407f822794c20d3c17c40ff85ee000c1ac865105ea2894498842d04f603d4113834f150a0bcc07f422785ee03d400183590ca2071617b800306b20bd451289310e8610b413d806f1d2e3da416081c5044d0be6001852c85ef23e434b800306110bb61ea8c5c85870b6416142db85b6048c1ff42db95c61cdc55f42c180863c7c42742b18d3e1a5c47742af9dc2198c77142a783de3e5c0118a41037a04fc24042a5822e32f207cc08103de03e206ec05b01b90a5e14b83df07ba2de214bceb107d22d62149c7d5177d0a2e1c88710816f06f405b40e781ce1dba016c02d17d9048e1688122850b107c0c4411980863ed4116874302320092140ccd90af50986269811084bf097c21b889a84bf0b942a286f083bb077416087e9182109461f689a2849301547dd423d803a0bbc1d941fb944a07ea11dc6930d1e3fb2104c1ad041108e6075825a846f0cac12e4235925e279c14989c4844f289442082a30fa50886512888710f2227414982a310bd084e4f8821189fe222a0dbc5cf0e86213a0bcc53502f207cc0db420d884201ea103c41b00f50806213855508bd078620f807a8347102c03d4193960626ba0c8cb3b166a1064555418d98fa0f44641406f80de06341e983d116ad06361e18e9482f7) (q (ReplayFast.packedGroup 6 0x2641bb407f930a03a41aa406b8b5a037c56186a1052a085403f817303c601ac34984ef09ea13a41ee82eb12ea14f4098897b06aa172c28c8b751f362d541a8859b076105ce43585ad10d905c6234801a82db13b4170415f886a114c836844a82a70564349844a829f08ec1b641498b2a1644774414183060cba09fc015017504be24f80a282570b541698c20824f119c41d801a81d70a0c17981d8807f03ac07a803f008e097412d812700d2032425a85cf00dd049e093803f01ea09740958269073104ae01f80eb027e049c023817281d703ac097812701ea00fc095899720c104ae09580eb025e049c07a803f132e1b52095c03f01d604bc095812704d213dc81e40eb825e049c34b80eb015904be09580f5007e010c50c8069019202040f7823b02de1304319412b81ea00fc12e41298626272a093c03f01ea097434f81270d4202f2093c6a101ea0cac09787d9151613e481a41218896006a08ec38d173a00c460c411581d604547f6411b81d609c407c411581d613fc13886a101f327b451589c900d22da2078ca2500d20472075c69901d61a6c27d86970f6103ae0758699034d03ae34c8a2500d21a6c11040d386c226c2063c12909c902f607a80bd018b0cac7f640bd80d202be05684fb0f6502b657e8886810f19444cb406980d205fc03480f505460cbc043406981ea00540344087802a097407a406984ba031407a40558b96187c034878b0bee1a1c02a40698c3e1a2c34485d50c9d01563b5866a80a7289421a8f6b087901061628ac4806b13fc4c2401f803e0e4401a83cb1cfe0f447384035803e00d428a401f803e01a47d180410966044402984ce80830104379859d0129014e01a87f5067900d68008569006a3e8c04381cd01e6207c81983911e56015402983fd08aa423423486971019021e0018087200216742b48fa3008202b404a8257002a00447d9807907223cac02a805307fa11542f381110d421532056c015200215a4020807907221cac795824900a60ff42f388350e39021e7d190010ad2010400a807907223cac02a805307fa14cc2f34035806a3adc0208023200215a40438059038e0094119839101a23dd40788faf1ebd021e011906d0e561c4201ac92b1f4640042ce82cd006a12e425580e1010e0d147408e831a02077c73d4087a00216747d180350972025416686a10006095c3db8fb30722203c0434035a0021674495804100461a1405680af006a41ec395828a815f0f8c7434035806a105420b8be6806b02bc01a83e31d1902be1f18e8e806b198401a40ad9d0239f41068be2814b1644263409f81ea006a04ec0f51b35025642586530139021e6cd801b079a365203ec07d02a5014e02c80528037021c00d8dcf056a0d5a047c1670fed006e043808f1b961924001801b187a333c16e89b10b2a1284117832902a61b940c287671b8e3ffc23e408f8036186414f401b86ae3ab404d8095199e372c2c5809f1b9e192400d8d7503d23ffc3c086e90e0d006e6e5809f1b9e19246e6835701360254667801b096612e46e38dc90c1214343c086e917f20f445dc8daf011e2c4c02c80d31e920a9c1c8401b80360d5a04fc73906ad026e11780030ab902561ab80951626026c6e38489091a37241d48dce813702545898487070102566e58ccf049a02546e78499091a37246e380131b76086c6678dcb0b1628dc1858bb90806061c1994095890e2122047c3e91b95021e6e583e91625021605284e4809f2ffc1eb83e31c71005600f8015009e1a6c0428a25068a253c329868f0c3213ec43c887b0f8609cc44581ed06f20d843384085809e1a6c00f8015046a28944d68885138a0c4c53a86530d1e18b4081900115a23982027c0151fd9007e00a8fed009e000c195870305fe005400f886303f5007e5128015068a08d46e6868f144a0d1400f8102809f137c001832b0e060bfc00a843508be3ecc34781fb003e28944db8885069a271200fc4fb0a4a0dd443c40158d26007c00a86a101020d7c1b980af01c1007e3508693002a07dc04a80ef0f5a03cc00f8703046a000c03a8a2506be0dcc07084e5010a027c02783fb00f6064c094808e810b005411a809501e60dcc27281f701de1eb41af80e108b6000c03a8533015a04a40428086812b005400f81f7046a000c03a86930d320d7c1b9832f10b241ec299809b012a1ffa04dca250f6e139405689af13de27b40b689e4802b09e411d801f03ee000c03980750f6e005404d80f91f4605e417386a10f7602f4194815d0c66053c23f87951f461c0c0af40bd803e1a64197409b8d42000c039853d054e1a6400a823b003e0cbc3dd809582ba044200fc095002a007c04d87b70ba2025411a87f900f602f43c4853d0a9502f6350833d0d3223bc060409b84f2025600f800300ea3f9c350869306e60d7c001807503ee007c04a80e10136139204ac46d1e46050408981d5019e025204dc127003e1edc2e886a10d260dcc1af8235000601d4043812910f6023e41e82730de616740fe4087824e1edc5128193009e39e4057853304a1007e34986a10006031c0fb823500e601d4512808f0f6e021c1af837309ca007c0e981d5013606043d480e1015a04a40c982511cf102b6512888710f6141443e409f86e60d7c07084e5144a02f200fc087011e08d4350869306e61394512835f0f6e) (ReplayFast.packedGroup 6 0x3b1c09c82c70b7e38446aa8d68821706b455b85030215047e329864d04b201aa08ecee71ca6194c326839a823304fc12d411382263a840018e35056208ec08981591d41044e2e4801b1d3e03fe300807481ef289403485fa81e73b442f740ef84e621ea06fca2500d21f4a06ec12d01fd008601080f4811b008c7a740398072306202dc05b0119033e1f280ce81af045444e40b3844e13ec3e34003944a000a010c32b01d1000e80f8003016602bc09083690007008400140c5802a03f2001c003002a0322059c6a1018a000e001809f8d42085a001c0d7000611a4059809e81b7076c19840d7816603d42ff801a81ab18dc29740b38006112c34f86970669000e07a800301660aa426a40b3944a035406b8183016610d417f85c904fa041c01a80f510be249c1c2892081af000c50c8907016629f436d822915b607dc2f340d58a72000c07a8a02819f2d141f48e7e817f0754785406180c21a44593406187920f846ff403580c200d434c8f26807f00fc7cf40b98af20aac13640b18e563eec3a5871c8093348c024801a81273b9c00d80758be201e2039cddf1df2024c77c80b9017e000c07b80ef00ea01cc06f8d2f0162303c77c846b0dce1b0c36f873d07ba3ad40268ed70f06103437981991f463bdc2b584c9090e12ac7788f2120160f9c00040bf9df20f741e88eb507223b12058cef90162207c02c80b987a23b12058cef901e6024e1f18ee881231644727408d833a1c8203fcaaf0fde3d7203cc8871a22279c27f869913d9017e291889f02d9014e38689d680872bec129824715e5009606481f50669008e02181a5033606b4011805300be01fc03c82571e06009434c808d109a0874111822b210e170c09e842b0232230a046c0250d320502012c18300be01e40d2819b1e06095c03f8053035a008c0218093027a009411f900901220234197885108ca12143f980d6811b06940cd80791e0606b40118093008604f402f8329011902460d2819b00f23c0c0d680230126010c09e81830d2e0242049c18300be01e40d2825700fe014c843884d0a2611a2048c08d065d01e603f819b034a010c04887a500f1024612d805e811b4024245407f80be014c0d680230336069402180b111da03cc089834680bf014c0d680230336010c02f807f11da05540ed894480ff02e402fc05300be02c419a86a10d3e11a202fc0b10d3202fa029c1ad004606bc0cd81a500861cfc02f8f9700fe014c0498091066a0cb434b811d03b202340aa409180be06b4011819b034a035406780d501220694426908681ab024c0d681a5035e017c7cb802303360352048c09300a601fc0d681a5035e017c7cb802303360cbc048808d04c9024603f832f0126014c06d808d8d2e0234048813081b7017c0d6802303360694067c1bf0279024e0d681af00be1cfc011819b00860a9c05885eb04660952029c73f0126000c029807f01260cd434b873f0895024e0d681a5035e017c7cb873f0046066c02180cf012603567958264812706940cd81ad0e7e017c01181bf027a02340498266819f3e5c01182a704ea0dfc218845280a70694029407f80fe0cac39f8fec80ff06b40d281af00be3e5c39f80230086000c03f80cf011a0a8406a82750886037406d82410e260bf43f5846e81b71a7c41d40cf834a066c39f80ce80ff06940cd873f00fe033e0ec869b15ba0cc203fc05f096a06b439f80230086023422187cb033d017e093869b019e017c2b380031e0214b202fc0cf144a1cfc0d681af0336069402180db00fe017c80484d280bf075c02f880f024101fe011807f0e91036e39f839680bf076402f8282819f049c0d28043047e147c0a380db047605bc067872b01b61ce429640cf835a008c0cd81a50216033c26040db8a3e06b401180db0216032206dc0432012051c42881ad144a3e7c39f81af026e036c365830f0aa204ca06dc137024e010c80481ad034a08fc5128f9f0e7e06bc0e48fa904123e8c78c811f01b612140af4137808640240a38851035a3e7c39f81af05fa03ec2e04127808640240934131826e006a093c73f061a010c3d7411f823e0c3c1ae411d802e053406a8287024d03a605e817f101d02b61618f0681430284056407f839e01fa069c31f023900ee33a86a4805b00ec01640a180d2227204cc44105d101fe0eb815a80d733ac4c086a101ea33ac4c0869312b226240698959013221b40f2898901422614035817302e901ae4ac8ceb1302026403f886d03ca26141c187230eda1c7c3be898901d202843e089630b9614ac19c8a790bfa25bc4bd85e100d620d4846896b101602c4221854881d303a4098896e82eb1cbc53c413189ea21b2074c0e919d61a4c4c040e986a202844ac8099130a33ac4c0898900fe21b40f283830e461db407489630b9629e42fe85e100d625ac22d880a81d3026467589811f9e01fa050c09902f2261204ccceb0d3a260203fc98912b223844c2813101d221b403f8175051a000c49e862300f602842988099136105d60ba81798892258a0bac8370e461db42fe81738b96258a074c98512b2202c074896282632614470895913122604436836310ce113419084e280ff23845618959131201fc405898506c607dc1aa84490b961c9c49e813108b60702098c07f101626141aa844906c6172c393893d019e14c400189110142)))) (q (q (ReplayFast.packedGroup 6 0x6341e283dd191101766d683dd1bb9012600a8390806f00547dd4035803e00dc59f8035169a000c2cd8f5b165a092c57283a7090e162c0708095011e12c40868b46806b007c2c38037167e00d455680cf161617c4572846b0dc61d8c02e80d4806f0e744644035819e00d45a6806b169201ec01b8b3f080e027c5a14037819e01ac5a48035169a007c58585f115ca091c02180bb204a06bc5a780e10942192401b82dd021e1584024406b806a2d34067806b167e01ec20580d596860134404406b806a081c5a640358006092c51280d5003e0974035803481ab1a5c0db8b4d003e01d458540d1858a0382067c3e5168901860308df51bde0f5458e40cd889605c204ec04308d1026e021801500da3dac229407182ee1c62036c043013501a6034807080570054036401f805638ac0018e8d019a03dc0158e2b00063a3404e801f169603bc0268806819b03645f280cd032a03c45f240cd805638ac0018e8d013b002c03d402b80f6033c0158e6d01de107c0668be480570344746809d01c2007c5a5816300560bfc682824b012a0b442ce906f16da051474386e717ca126c03240d1813a0bfc06a809520de3a1a04ec09d01a240ea07bc1e11cd9034600f80d081e339b406680ef81de007c15e8e7e81df0f9473f40df944a054a06cc0691b35035606a853917c90356512807b081a0c1c73b40d191920af43178e7f00860e52066c39d00f6033c20d80cd1d0d033e11a8e8c819b0fbc46440c599960f44669403b8b3a00ea059c0b307ba3002059cc0117d60fa41e88ab517ea0e4404dc069003501f62ca807c8123165404840998632324a034c0690086031400a80430132026c07a825b0fea0344217877f0a59026e00a8183113a289403c804320da0c8c35c89910a7210fc2f9803f02ca325204cc043002a3e943698183144a01e407a81ef047601ec03b9027020203dc11c85cb0fea0f3a044c10916b61284566406d81fa010e11d804300f5017e01188be8087060c04d8a2500be010c06f81931b1e060c0448043019a037c5128079134226b443989b302ae08944ce85e30546262a021c1830112010c03481fa8087060c0448435144a01e4021809900da186405380b310f222143e183611e4902ce18989c5147a079c2ba86890449029e4e5831311150266512807904e6172c094406d8306010c477805f0ca5010e02f809b1b1e289403c805f0306010c0448435020601b46c0405f80be190c04c8183144a046c050409f840201ba02fc2ff0306022421a8a2500f2017c04f821f13d6029c4f485811391029e7f1831506c2144204fc1830112289407c80f109fa028202fc08900bd026e001801504ba005400183588133010c038c015140501b62e5841b06ea272a02fca2501de062c029404b9b3a038402580ee8087024c04f86510126060c00182ff0112117c00a80c9065a1aec038810700860bcc04c805f115a10ec059806d01b1017e790861300be035204cc0d1144a23ec81380f5067608f40c940718126060c00a80c9065a022422f80d108de057442381cb02d6022422f809303060054064832d08de3ed42138f2102ba132451280350d76000c04d8613013201ec03885f1041d017e1a1805e8137024c17f8183011200540648435013e11bc34784c9144a00d4001845f014e033c267856d0026026a067c1d308be109c285886f0a8601ec31885cb00e1029e26484d30c26026e04c8071013601ea036c089086a28942e5806d059d027e0498183002a054404f87c50112228a04fc1410125026e01a85cb10060dd44ad404380863faa044c089012700542bb406b8b5a16c4035408981121a6408840898d320054350845b065e0a043c2403f804a044c04d8739011200fc08f4089807e1ce400181c3090e12e4259809f0112024c6a68d4b1a92351c324858d0c1214dc3bc877b0d561d8c00d85f10f4d024e39c8003038612e424384b3013e006c30080a701263ba2053c089019e347c053814905b20d4a067c5a5107219240678d1b1726182410c85b4819f0b6450240a79dce3b7c2488eda813f007c06740898cca0aba01fc089038600fc04f84b301fd02260e184b3097200fc04480a70ab2073c13040a7807e0224001860100361c0c39c80c901d1022600d80030c021c0c39c80c90d320cac057403f8e72194c39c867e804b044c04d803f0112009439c864c804b022438187390c86009400d80030c02190c58286a104d22072044c7390112029c193869901f603fe1b3846e81f7006c34c870300060cac0648601015d029e39c86528113070c25c808900ae3d2c83d8fec8113020c03587390006095c0128601003602243508020811309a43f6408384ba01aa024c589200a1c1a01fc09b022600fc6a480490006352c07f801a80931ce408f403f80920c9c01f8d1b0c1212340858d210112192439c88390b4a006c5c985b50e4a1d7c68e87670a1900fe04480490c920c9c39c810b008e0fa400d860102321c9407d80790be20474102803f08da3d240c3874b027a300c041803308d61b9c36180a70161047622782c71c250466300825b0be600d2024c10b01121ce4774801b0c0201242f881ad023200d2085c7390006047a044c7391a3e0224001811c81131ce47738d1f1dca006c0b480f504b60c9c76d8725091a3b7c330810b180200cc044842105be) (q (ReplayFast.packedGroup 6 0x28c16b89e100650096007807a800f001c00dc2b50015005616e8134801700940294007800e02c400581150029002e0618052800f02c406a829d00da001c33a890100160c941948633016a19d40388fec8017023c06a800712020e1c0ff83370cea02c411a80d300361a84005401b853a01b47d6837301ae01740c3801b1aae2ebc02581248037006c02982d1014e30b45c085cb0249001e0588007071202c4003804301aa1c0c030832f005e0bc419f82c9056615cc05c8fb3120a135c26288c2808702c4003870301aa0a7403684df06560ab419f802f80a600bc18b400780a6048c11a829d00ce028c021800705ba039c72f803300ce001c20f809517b900ce14e8067000e00cc0c4404585960112005c00b046a033400d80f3192a059c00a4075820e01b65ef86992085017e048820a80bb035c039404f80ca2b5c16e8af28097001451f404585a20382021c04f19f60234732403f8c3e1874286401590f6006c00a88850d2601dc44585cb00e61a8400b40158a9e012c0218045002e005407a823b0d361cc45fd888910ba0c041a8803e808b08d411d80451115010e02181eb10e2178c14782250476222a025c54f008611440258085001602ca029cc1b13621a6447b4051888a320a026c00505c901162e58072805f28940784023944a01d200dca2500f1005e51280a0802b289405e4013944a03e2006ca2500d9002e512809c8013017c00480810012000c25e84bb001603ec501852d0296025c12d80f48017002407d84bd00dd002600480210199002600484b5097612f434c86a1065e3c8451286a10d32008c005807f002e02ea005c00305ca13aa004c23b01d90016056800d005e002c0098005172a002c31f8bc307d22a9c09d8105001201f45dd4013805e002c00283e90832006c207802f0016001400a8045020a004c5884015802a106400d840f001a00bc028805303be0024588804d161d00268008e9d0011014e6dc82011b890146017800b07a20012022cdbd009a0f446d840158832006c207802f001600141e88ccd009a332a006c59d06de00ba005d02500290016002802f00320ea41e98b16800b2efc669800d003600145fc86df0e7a00bc00c800b002637446ee81df091a310c358804709723e7c6bd402f805e01140288014805f00bc5de84150036102c5db804d052500be2e4802e802b0054029405585ba017200aca25008a00541d286f300be02d42b4856b009614f40d5826303e6130c07781d90372026c1dc80be80a703f4329874f049e020a017c073084210644b68dd50036013441f4025804a1a84017403f944a01e410985ad08920152017c0a9144a08ec11a8073004a00bc34c8052805f08ec01784ff10f500be512823500e601e42e58210804b28940128021002900960128a25068a02741c54025944a0d140578a25068a24ec0178a25068a0e7404e8024805f289403d8235013a00bc01f40af813a0c12010ca25004202ba056c23500e5017602e8ddd07d20f4458d8049028502a651281150141027e05686ad01170afc000407380e62c641f48dda80e7376c0398049011501ce6d583dd1bb5013e091812b1a5d00ce097800780e600cc6c0804f19e238e411a8e3b124a058412c80970fea38cc2118007015239a2003c5bd048e001c80d40738066027c06080730192033c1f18e4c819f01cc07b83e3001a01ea064c40100f5030672983d1009238fa04fc03301820cf2039c0730065023616e80a280e724ac73080491c8900ce0468ae3049e01cc5978033155601140288b39167a194c324808280672ce42c8809f166a00cc5fc86df0dce1b8c39986c30ec6033c0398b2f013e032459a40cf8f462cca064c04d0681027e03d8073165e037c59d84350802064407b8b3280e701cc046c235167501ce0398b3715c6027c0398497166d01ce039808d1d322ccc203807a80e70e74039408d873a2b8c59780a3011a2cdc252809f849e1dba046cb2f00f6101c2088b33013e2cd2039c5c9092601ea038c37300e20db2032c07316f900f60de803c806300c4032407f81b203d201ac01f07d200d201cc117011900be05883df00fe104c7ae402d805e00b401c40b5944a02d407a80c9016a02ec06480cf009602d40d081a9065e03ac10e814f03ae32cc07840cf819202d434c80ae819302d407a832b0d3e1a8407440b5816a280c06480cd944a0052064c04b0352068402281b304863fd401184c3028a159c06680ef09520322066c37f0332133423c80ce802b005406640df802a037a07ec0150345008600a802081d3005407440fb802a1cb2057c015015d02c600a80b081f300543e640f7802a065200bc017038903c600a87b8816b005405a4005802a0012077c01508c5036600a87dc81ab005439540cf802e1372064c0150fc902ee00a880e8137005c13b4093802a418a036c015102101a600a881e80c30054795404b802a02ea021c0150fe100ae45d82c500c1005e00b8015802a28940368078802b012c021907b0126012c00a853d0a6a00ac3fe83a300d1024e02580150a7a1a64268404b802a07bc04d402b819e005604980150096032406a802a8097024c0c1804b066903567fa80688097220400a8093030603d40158003117e1a3c1af804a819f010c00a893480db1124036407d85ba01f204ac0150461023e00a820280d7) (ReplayFast.packedGroup 5 0x1c002831d09b2007414483b511660b1c36f84c91ba61cf4013400f8002001c11b8053045e003c34080b500021a843e28007046e000c029822f1dfa0ed436f86e70e7a00840058007000a22cc2648029002a2c1a014c2c5187e3104013c4892015008e029800b03ba00a4011802680530afc0684027801637ac16b8c548003000400180530016009c004809f001a008c6f582c71d21009e000800700a6002c0ee8291010e035a000c0010036001c000800300460a5a00dc0071405000605a801b0012001c001805300020b1c1f48b1b00460192000c01b064e00240018053000e000400e80d700421a644cb40018016000400384d920fa2ca44498062803b039437287670016000403987731aee1d44246850d1d3a35e200dc22f00a6003c003808700a6001c06b801b058a00a200dc00b000e0fa4583401580e62eb46188d7902ca126c018400f800602d40038efd076a1b8c3b1800b002a15f400e83f50be20b1c5c1800f014a187c2ad40178016001c01540138016001c7b840118016001c548400d80160b64045400b8016001c1ac800d0017002c00d800704ba08dc3508021000a2aca005c00b007a010c196400d8086036a005c00d000e097412d8053001600e400880930d51004600381f90069002e029800d0036001c12e80030016167439c803f096e004401381bd018e005a006c01b000e0974009802f016a0032017c6510075004e00d800704ba096c1778047022e0a942a9802e801b001c12e805304b60bbc001822f1dfa017c36f8741029e00cc19b80450042005c349807100260374006404580e6015461687e7170100ce19f826a803700dc005800900a6006c0198007133e0b5c421403f8c6a1a3c2e3402f9e2a15cc7db822d0572016a00dc01b005e1bbc005402f805e006c004800a805f00f411d802f0e6208740cb827e805f001c00d8045035a215c0d8823b030e08bc0298235005e0024192859304161b943b3805d01ae065c400804d0e160624223803f1ab6032c5d94045805e0c9411d837280870bbc03a401b803600dc003865107120a0201ec00706b100de0038359005f001c12e401b803602d4003805305b60f7c017401b806e006c0018053062e03d411783df000e022402782850f0d00de029803707d2014201bc007159a0b745ad402f82460234432401b803608bc07a829e8037001c12e806c800f001c0058009067a015c01b40078036001a013c011016e008c01e4007804e001c017806a800f001c02982d70c5e00be02c8068804f08d401780270067008435080a8804f001c029859f004e0b5c6214027800e014c2cf82d7004d00be0038053008a))) (q (q (ReplayFast.packedGroup 3 0xf6c0558099002e025c4d4401580162992009c0b500a6000c000801300120054005851a802b004c004872500a60004005882700a60054163820d181900560058025178d004e05a805300060004007801107a6006403d400f8016328a002c00b0621000600080050d42000c029800b00460024010809e800b00040018005001e002405a837d0b16014c117800b000e215c00d83b500de1b8c25386ff04de0a6c14c85f105f6038c416400f845e001c002802d00020df42c5800300a6002c007806f094e09bc14d85f10cd20f7c009400f800e27f2002c001000e08dc117800f016a1c9435083270012000c02980210016) (ReplayFast.packedGroup 2 0xc002800d800201b2002c0090016001c1b5866f058e014a001c003048a091c00840038016001c00a836b049a0102000c00704ba014c0008003001605f400f80090019000e02980010026000c0048007001620ac1ef800b1bea0b1c7594003802602d40298001002a000c005800704b60044239800f000a)) (q (ReplayFast.packedGroup 1 0xfa400080050092000a000c0010189001e0008cd2800b0004664400395be000601b800100da014c002800b000e09141238003001220aa002c00d00a6) (ReplayFast.packedGroup 0 0x30d420002001cfed0d360006054800707ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22469 : (runProg 6 (evenMask 217) (s22469,get4 s22469 0) p22469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s22469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5485,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1927,(R Z7019 u116 116),Z1927,Z1927⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),Z7604,(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5863,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2133,Z7133,Z2133,Z2133⟩,⟨Z3222,Z7716,Z3222,Z3222⟩⟩,⟨⟨(R Z404 u88 88),(R Z5112 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R Z6790 u116 116),Z1397,Z1397⟩,⟨Z2295,(R Z7241 u82 82),Z2295,Z2295⟩,Z3553⟩,⟨⟨(R u79 Z659 79),Z5308,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u64 64),(R Z6887 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2538 113),(R Z7502 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,(R Z5581 u90 90),Z951,Z951⟩,⟨Z1944,(R Z7051 u82 82),Z1944,Z1944⟩,⟨Z2984,(R Z7631 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z247,(R Z4989 u76 76),Z247,Z247⟩,⟨Z1236,(R Z6591 u116 116),Z1236,Z1236⟩,⟨(R u44 Z2152 44),Z7169,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7752,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5193 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,Z6810,Z1413,Z1413⟩,⟨Z2360,(R Z7276 u82 82),Z2360,Z2360⟩,Z3616⟩,⟨⟨Z705,(R (R (R Z5329 u22 22) u86 86) u90 90),Z705,Z705⟩,⟨Z1758,(R (R Z6914 u82 82) u116 116),Z1758,Z1758⟩,⟨Z2594,(R Z7522 u88 88),Z2594,Z2594⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5794 u102 102),Z980,Z980⟩,⟨Z2038,(R Z7091 u88 88),Z2038,Z2038⟩,⟨(R u63 Z3035 63),Z7654,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z300,(R Z5034 u76 76),Z300,Z300⟩,⟨Z1294,Z6732,Z1294,Z1294⟩,⟨(R Z2184 u108 108),(R Z7193 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3375,(R Z7794 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5224 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z6830,Z1479,Z1479⟩,⟨(R Z2396 u102 102),(R Z7340 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3703⟩,⟨⟨(R u15 Z726 15),(R (R Z5365 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),(R Z6957 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z7543 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4923 u76 76) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z5826,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7111,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3194,(R Z7685 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z359,Z5071,Z359,Z359⟩,⟨Z1311,(R Z6751 u82 82),Z1311,Z1311⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z7219 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3489,Z7828,Z3489,Z3489⟩⟩,⟨⟨(R u44 Z569 44),(R Z5282 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1513,(R Z6853 u116 116),Z1513,Z1513⟩,⟨(R u49 Z2515 49),Z7422,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3810⟩,⟨⟨(R u15 Z762 15),(R (R Z5404 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1834 36),Z6984,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),Z7567,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4781,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z886 u22 22),(R Z5529 u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1931,(R Z7031 u116 116),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R Z7609 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1189,Z5957,Z1189,Z1189⟩,⟨(R u44 Z2137 44),(R Z7142 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3238 63),Z7728,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5158 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1401,(R Z6794 u88 88),Z1401,Z1401⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7247 u82 82),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3572⟩,⟨⟨Z676,Z5312,Z676,Z676⟩,⟨(R u128 Z1645 128),Z6891,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2543 49),(R Z7506 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4823 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R Z5717 u102 102),Z966,Z966⟩,⟨Z2007,Z7057,Z2007,Z2007⟩,⟨Z2990,Z7639,Z2990,Z2990⟩⟩,⟨⟨(R Z270 u22 22),(R Z5008 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1273,Z6718,Z1273,Z1273⟩,⟨Z2156,(R Z7173 u82 82),Z2156,Z2156⟩,⟨Z3319,Z7758,Z3319,Z3319⟩⟩,⟨⟨Z471,(R (R (R Z5199 u22 22) u86 86) u102 102),Z471,Z471⟩,⟨Z1429,Z6816,Z1429,Z1429⟩,⟨Z2364,(R Z7289 u82 82),Z2364,Z2364⟩,Z3620⟩,⟨⟨Z711,(R (R (R Z5334 u22 22) u86 86) u90 90),Z711,Z711⟩,⟨(R Z1762 u100 100),Z6931,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z7528 u88 88) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,Z4894,Z88,Z88⟩,⟨Z984,(R Z5801 u102 102),Z984,Z984⟩,⟨(R u36 Z2042 36),Z7096,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u44 Z3085 44),Z7660,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5040 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,Z6736,Z1298,Z1298⟩,⟨Z2189,(R (R Z7205 u82 82) u88 88),Z2189,Z2189⟩,⟨Z3412,Z7801,Z3412,Z3412⟩⟩,⟨⟨(R Z510 u90 90),(R Z5238 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6835,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7380 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3741⟩,⟨⟨(R u15 Z737 15),(R (R Z5371 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1822 36),Z6969,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,(R Z7548 u88 88),Z2753,Z2753⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4929 u76 76),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1072 u86 86),Z5834,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7116,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z3198 u64 64),Z7689,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z377,(R (R Z5076 u22 22) u86 86),Z377,Z377⟩,⟨Z1363,(R Z6755 u82 82),Z1363,Z1363⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z7224 u82 82) u116 116),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3496,Z7832,Z3496,Z3496⟩⟩,⟨⟨Z586,Z5289,Z586,Z586⟩,⟨Z1536,Z6862,Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z7471 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3826⟩,⟨⟨(R u15 Z766 15),(R (R Z5413 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6993,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2859,(R Z7585 u116 116),Z2859,Z2859⟩,(R Z4593 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4792 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5554 u90 90) u102 102),Z917,Z917⟩,⟨Z1936,(R (R Z7039 u82 82) u88 88),Z1936,Z1936⟩,⟨Z2935,(R Z7615 u116 116),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4968 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1199,Z6025,Z1199,Z1199⟩,⟨Z2142,Z7154,Z2142,Z2142⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7732,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u1 Z426 1),Z5174,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,(R Z6798 u88 88),Z1405,Z1405⟩,⟨Z2350,(R Z7257 u82 82),Z2350,Z2350⟩,Z3589⟩,⟨⟨Z690,(R (R Z5319 u22 22) u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6901 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7511 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5729,Z971,Z971⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7082 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z3013 u90 90),Z7643,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z275,(R (R Z5022 u76 76) u102 102),Z275,Z275⟩,⟨(R Z1285 u90 90),Z6722,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R Z7178 u82 82),Z2170,Z2170⟩,⟨Z3326,(R Z7766 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z480,(R (R Z5205 u22 22) u86 86),Z480,Z480⟩,⟨(R (R Z1444 u76 76) u90 90),Z6820,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2368,(R Z7308 u88 88),Z2368,Z2368⟩,Z3641⟩,⟨⟨Z716,(R (R (R Z5338 u22 22) u86 86) u90 90),Z716,Z716⟩,⟨(R u36 Z1774 36),(R Z6948 u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2666 36),(R Z7533 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z113,Z4901,Z113,Z113⟩,⟨Z988,(R Z5810 u102 102),Z988,Z988⟩,⟨Z2046,Z7100,Z2046,Z2046⟩,⟨(R u128 Z3110 128),Z7666,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5051 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1302,Z6740,Z1302,Z1302⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7211 u82 82) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3434,Z7813,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z518 15),(R Z5259 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6839,Z1500,Z1500⟩,⟨(R u44 Z2465 44),(R Z7395 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3763⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6974,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2777 u22 22),(R (R Z7554 u88 88) u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4937 u22 22) u76 76) u86 86),Z162,Z162⟩,⟨Z1130,Z5841,Z1130,Z1130⟩,⟨Z2107,Z7120,Z2107,Z2107⟩,⟨(R Z3203 u64 64),Z7698,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z390,(R (R Z5084 u22 22) u86 86),Z390,Z390⟩,⟨Z1370,(R (R Z6761 u82 82) u116 116),Z1370,Z1370⟩,⟨(R u44 Z2255 44),(R Z7228 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3517,Z7842,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),Z5299,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),(R Z6871 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),(R Z7490 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3831⟩,⟨⟨(R u79 Z787 79),(R (R Z5417 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,Z6999,Z1896,Z1896⟩,⟨Z2872,Z7589,Z2872,Z2872⟩,(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4798 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5566 u90 90),Z940,Z940⟩,⟨Z1940,(R Z7043 u82 82),Z1940,Z1940⟩,⟨Z2965,Z7622,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4975 u76 76) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1203 u22 22),(R Z6359 u88 88),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2148 44),(R Z7160 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7744,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u65 Z441 65),Z5183,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z6804 u88 88),Z1409,Z1409⟩,⟨Z2356,(R (R Z7269 u82 82) u116 116),Z2356,Z2356⟩,Z3596⟩,⟨⟨Z697,(R (R Z5325 u22 22) u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6905 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z7518 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,Z5750,Z975,Z975⟩,⟨Z2032,(R Z7086 u88 88),Z2032,Z2032⟩,⟨(R Z3017 u90 90),(R Z7649 u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5027 u76 76) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1290,(R Z6728 u116 116),Z1290,Z1290⟩,⟨Z2180,(R Z7186 u82 82),Z2180,Z2180⟩,⟨Z3343,Z7780,Z3343,Z3343⟩⟩,⟨⟨Z484,Z5218,Z484,Z484⟩,⟨Z1464,(R Z6826 u116 116),Z1464,Z1464⟩,⟨Z2381,(R (R Z7317 u88 88) u116 116),Z2381,Z2381⟩,Z3668⟩,⟨⟨Z720,(R (R Z5350 u22 22) u86 86),Z720,Z720⟩,⟨Z1809,(R Z6952 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2701 49),(R Z7538 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4915 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5814 u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2050,Z7107,Z2050,Z2050⟩,⟨(R u63 Z3128 63),(R Z7675 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5067,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1306,Z6747,Z1306,Z1306⟩,⟨(R u44 Z2243 44),(R Z7215 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3463,Z7819,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z555 79),Z5266,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,Z6846,Z1506,Z1506⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7400 u88 88),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3773⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5397 u22 22) u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u36 Z1830 36),(R Z6979 u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7563 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1155,Z5850,Z1155,Z1155⟩,⟨Z2113,Z7126,Z2113,Z2113⟩,⟨(R u128 Z3218 128),Z7710,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R Z400 u88 88),(R Z5104 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1390 u95 95) u123 123),Z6772,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R (R Z7235 u82 82) u116 116),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3536,(R Z7852 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z648 79),Z5303,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6881 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z7497 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5460,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z7009,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u64 64),Z7596,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4748 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4775 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5496,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,Z7020,Z1928,Z1928⟩,⟨Z2912,Z7605,Z2912,Z2912⟩⟩,⟨⟨Z194,(R (R (R Z4947 u22 22) u76 76) u86 86),Z194,Z194⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5865,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2134,(R Z7134 u116 116),Z2134,Z2134⟩,⟨Z3223,Z7717,Z3223,Z3223⟩⟩,⟨⟨(R Z405 u88 88),Z5135,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1398,Z6791,Z1398,Z1398⟩,⟨Z2300,(R Z7244 u82 82),Z2300,Z2300⟩,Z3559⟩,⟨⟨(R u79 Z660 79),Z5309,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u64 64),Z6888,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2540 113),(R Z7503 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z5599 u102 102),Z952,Z952⟩,⟨Z1977,(R Z7052 u82 82),Z1977,Z1977⟩,⟨Z2986,Z7632,Z2986,Z2986⟩⟩,⟨⟨Z256,(R (R Z5003 u76 76) u102 102),Z256,Z256⟩,⟨Z1256,Z6713,Z1256,Z1256⟩,⟨Z2153,(R Z7170 u116 116),Z2153,Z2153⟩,⟨(R u128 Z3316 128),Z7753,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z6812,Z1414,Z1414⟩,⟨Z2361,(R Z7277 u82 82),Z2361,Z2361⟩,Z3617⟩,⟨⟨Z706,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z706,Z706⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6915 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),(R Z7523 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,(R Z5798 u102 102),Z981,Z981⟩,⟨Z2039,(R (R Z7092 u88 88) u116 116),Z2039,Z2039⟩,⟨Z3071,(R Z7657 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R Z5036 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1295,Z6733,Z1295,Z1295⟩,⟨(R Z2185 u108 108),(R (R Z7202 u82 82) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3378,(R Z7795 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z507 u76 76),(R Z5231 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1481,Z6831,Z1481,Z1481⟩,⟨(R Z2398 u102 102),Z7352,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3704⟩,⟨⟨(R u15 Z727 15),(R (R Z5366 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1819 36),(R Z6958 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),(R Z7544 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4924 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1049,Z5828,Z1049,Z1049⟩,⟨(R (R Z2079 u100 100) u102 102),Z7112,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3195,(R Z7686 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z365,Z5072,Z365,Z365⟩,⟨Z1341,(R Z6752 u82 82),Z1341,Z1341⟩,⟨(R u44 Z2248 44),(R Z7220 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3491,Z7829,Z3491,Z3491⟩⟩,⟨⟨Z579,(R Z5283 u102 102),Z579,Z579⟩,⟨Z1516,Z6854,Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z7443,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R (R Z5406 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6985,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u63 Z2815 63),Z7577,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4370 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4782,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),(R Z5535 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1932,Z7032,Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z7611,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1190,Z5959,Z1190,Z1190⟩,⟨(R u44 Z2138 44),Z7144,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3241 63),Z7729,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5160 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z6795 u88 88),Z1402,Z1402⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7254 u82 82) u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3574⟩,⟨⟨Z682,(R (R (R Z5313 u22 22) u86 86) u90 90),Z682,Z682⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z6898 u116 116),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2545 49),(R Z7508 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4853,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R Z5722 u102 102),Z967,Z967⟩,⟨Z2010,(R Z7065 u116 116),Z2010,Z2010⟩,⟨Z2991,(R Z7640 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z271 u22 22),(R Z5009 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1274,Z6719,Z1274,Z1274⟩,⟨Z2167,(R (R Z7174 u82 82) u88 88),Z2167,Z2167⟩,⟨Z3320,(R Z7763 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z472,(R (R Z5200 u22 22) u86 86),Z472,Z472⟩,⟨Z1438,Z6817,Z1438,Z1438⟩,⟨Z2365,(R (R Z7290 u82 82) u116 116),Z2365,Z2365⟩,Z3632⟩,⟨⟨Z712,(R (R (R Z5335 u22 22) u86 86) u90 90),Z712,Z712⟩,⟨(R Z1763 u102 102),(R Z6943 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),(R Z7529 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4897,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R Z5803 u102 102),Z985,Z985⟩,⟨(R u36 Z2043 36),Z7097,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u44 Z3087 44),Z7661,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5043 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1299,Z6737,Z1299,Z1299⟩,⟨(R u44 Z2191 44),(R (R Z7206 u82 82) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3417,Z7802,Z3417,Z3417⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5239,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6836 u116 116),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7381,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3756⟩,⟨⟨(R u15 Z741 15),(R (R Z5372 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6970,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2767,(R (R Z7549 u88 88) u116 116),Z2767,Z2767⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4934 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1074 u86 86),Z5835,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,Z7117,Z2083,Z2083⟩,⟨(R Z3199 u64 64),Z7690,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z380,(R (R Z5077 u22 22) u86 86),Z380,Z380⟩,⟨Z1364,(R Z6756 u82 82),Z1364,Z1364⟩,⟨(R u44 Z2252 44),(R Z7225 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3498,(R Z7837 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),Z5290,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6866 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z7473,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3827⟩,⟨⟨(R u15 Z767 15),(R (R Z5414 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6994,Z1871,Z1871⟩,⟨Z2860,Z7586,Z2860,Z2860⟩,(R Z4597 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4795 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z5555 u90 90) u102 102),Z922,Z922⟩,⟨Z1937,(R Z7040 u82 82),Z1937,Z1937⟩,⟨(R u113 Z2946 113),Z7616,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z6027,Z1200,Z1200⟩,⟨Z2145,(R Z7155 u116 116),Z2145,Z2145⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7734,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z5175,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z6799 u88 88),Z1406,Z1406⟩,⟨Z2351,(R (R Z7262 u82 82) u116 116),Z2351,Z2351⟩,Z3591⟩,⟨⟨Z691,(R (R Z5320 u22 22) u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6902 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z7512 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4868 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,Z5739,Z972,Z972⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7083 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3014 u90 90),Z7644,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z284,(R (R Z5023 u76 76) u102 102),Z284,Z284⟩,⟨(R Z1286 u90 90),Z6723,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,(R Z7179 u82 82),Z2171,Z2171⟩,⟨Z3327,(R Z7767 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z481,(R (R Z5206 u22 22) u86 86),Z481,Z481⟩,⟨(R Z1445 u76 76),Z6821,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2375,(R Z7309 u88 88),Z2375,Z2375⟩,Z3642⟩,⟨⟨Z717,(R (R (R Z5339 u22 22) u86 86) u90 90),Z717,Z717⟩,⟨Z1784,(R Z6949 u88 88),Z1784,Z1784⟩,⟨(R u36 Z2667 36),(R Z7535 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4902,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z5811 u102 102),Z989,Z989⟩,⟨(R u36 Z2047 36),(R Z7104 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z7670 u116 116),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5052 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1303,Z6744,Z1303,Z1303⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3456,(R Z7815 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z530 15),Z5260,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1501,Z6841,Z1501,Z1501⟩,⟨(R Z2478 u64 64),(R Z7396 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6975,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2778 u22 22),(R Z7556 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),Z173,Z173⟩,⟨Z1136,Z5847,Z1136,Z1136⟩,⟨Z2108,Z7121,Z2108,Z2108⟩,⟨(R u128 Z3214 128),Z7701,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z392,(R (R Z5085 u22 22) u86 86),Z392,Z392⟩,⟨Z1375,(R Z6762 u82 82),Z1375,Z1375⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7229 u82 82),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3521,(R Z7849 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z645 79),Z5300,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6878 u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z7491 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3832⟩,⟨⟨(R u79 Z788 79),(R Z5455 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1897,Z7000,Z1897,Z1897⟩,⟨Z2875,Z7590,Z2875,Z2875⟩,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4802,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z5568 u90 90),Z941,Z941⟩,⟨Z1941,(R Z7044 u82 82),Z1941,Z1941⟩,⟨Z2966,(R Z7627 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4976 u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1204 u22 22),Z6445,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2149 44),Z7162,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7745 u116 116),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u65 Z446 65),Z5186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z6805 u88 88),Z1410,Z1410⟩,⟨Z2357,(R Z7272 u82 82),Z2357,Z2357⟩,Z3613⟩,⟨⟨Z702,(R (R Z5326 u22 22) u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6906 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,Z5751,Z976,Z976⟩,⟨Z2033,(R Z7087 u88 88),Z2033,Z2033⟩,⟨(R u63 Z3019 63),Z7650,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5030 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1291,Z6729,Z1291,Z1291⟩,⟨Z2181,(R Z7189 u82 82),Z2181,Z2181⟩,⟨Z3345,Z7781,Z3345,Z3345⟩⟩,⟨⟨Z485,Z5219,Z485,Z485⟩,⟨Z1465,Z6827,Z1465,Z1465⟩,⟨Z2384,Z7321,Z2384,Z2384⟩,Z3686⟩,⟨⟨Z721,(R (R Z5352 u22 22) u86 86),Z721,Z721⟩,⟨(R Z1812 u100 100),(R Z6953 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2705 49),(R Z7539 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4917 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5819,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2065,Z7108,Z2065,Z2065⟩,⟨(R u63 Z3140 63),Z7676,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),Z5068,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,(R Z6748 u82 82),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z7216 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3465,(R Z7820 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z556 79),Z5267,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,Z6847,Z1507,Z1507⟩,⟨(R u49 Z2510 49),(R Z7401 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3774⟩,⟨⟨(R u15 Z759 15),(R (R Z5399 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1831 36),Z6980,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7564 u88 88) u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1167,Z5857,Z1167,Z1167⟩,⟨Z2115,Z7127,Z2115,Z2115⟩,⟨(R u128 Z3219 128),Z7712,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z401,(R (R Z5106 u90 90) u102 102),Z401,Z401⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z6776 u116 116),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7236 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3540⟩,⟨⟨(R u79 Z656 79),Z5305,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6882 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3845⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5461,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),Z7012,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u64 64),Z7599,(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R (R Z4768 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5503,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z7021,Z1929,Z1929⟩,⟨(R u49 Z2914 49),Z7606,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z5869,Z1187,Z1187⟩,⟨Z2135,Z7135,Z2135,Z2135⟩,⟨(R Z3228 u125 125),(R Z7720 u116 116),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z406,Z5141,Z406,Z406⟩,⟨Z1399,Z6792,Z1399,Z1399⟩,⟨Z2319,(R (R Z7245 u82 82) u116 116),Z2319,Z2319⟩,Z3561⟩,⟨⟨Z669,Z5310,Z669,Z669⟩,⟨(R Z1631 u64 64),Z6889,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2541,(R Z7504 u88 88),Z2541,Z2541⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4819 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,Z5606,Z960,Z960⟩,⟨Z2001,(R Z7054 u88 88),Z2001,Z2001⟩,⟨Z2988,Z7633,Z2988,Z2988⟩⟩,⟨⟨Z262,(R Z5005 u76 76),Z262,Z262⟩,⟨Z1259,(R Z6714 u82 82),Z1259,Z1259⟩,⟨Z2154,(R Z7171 u116 116),Z2154,Z2154⟩,⟨Z3317,Z7755,Z3317,Z3317⟩⟩,⟨⟨Z455,(R (R Z5195 u22 22) u86 86),Z455,Z455⟩,⟨Z1425,Z6814,Z1425,Z1425⟩,⟨Z2362,(R (R Z7280 u82 82) u116 116),Z2362,Z2362⟩,Z3618⟩,⟨⟨Z708,(R (R (R Z5332 u22 22) u86 86) u90 90),Z708,Z708⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6916 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),(R Z7524 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4888,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5799 u102 102),Z982,Z982⟩,⟨Z2040,(R Z7093 u88 88),Z2040,Z2040⟩,⟨(R u44 Z3074 44),Z7658,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z5038 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1296,(R Z6734 u88 88),Z1296,Z1296⟩,⟨(R Z2186 u108 108),(R (R Z7203 u82 82) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3380,Z7796,Z3380,Z3380⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5232 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1490,Z6832,Z1490,Z1490⟩,⟨(R Z2399 u102 102),(R Z7359 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3706⟩,⟨⟨(R u15 Z731 15),(R (R Z5369 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6960,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2733 113),(R Z7545 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4926 u76 76),Z139,Z139⟩,⟨(R Z1070 u86 86),Z5832,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2080 u102 102),Z7114,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3196,Z7687,Z3196,Z3196⟩⟩,⟨⟨Z366,(R (R Z5073 u22 22) u86 86),Z366,Z366⟩,⟨Z1355,(R Z6753 u82 82),Z1355,Z1355⟩,⟨(R u44 Z2249 44),(R Z7221 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3493,(R Z7830 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u44 Z580 44),(R Z5284 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1519,Z6855,Z1519,Z1519⟩,⟨(R u49 Z2524 49),(R Z7450 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3817⟩,⟨⟨(R u15 Z764 15),(R (R Z5409 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6989 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u63 Z2824 63),Z7581,(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R Z4378 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4784 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R Z5538 u90 90),Z888,Z888⟩,⟨Z1933,(R Z7035 u116 116),Z1933,Z1933⟩,⟨(R u49 Z2929 49),Z7612,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4955 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,(R Z6017 u116 116),Z1191,Z1191⟩,⟨(R u44 Z2139 44),(R Z7149 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7730 u116 116),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5161 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R Z6796 u88 88),Z1403,Z1403⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7255 u82 82),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3575⟩,⟨⟨Z688,(R (R Z5316 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6899,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5723 u102 102),Z969,Z969⟩,⟨(R Z2025 u111 111),(R Z7068 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3005,Z7641,Z3005,Z3005⟩⟩,⟨⟨(R Z272 u22 22),(R Z5010 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1282 u90 90),Z6720,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2168,(R Z7176 u82 82),Z2168,Z2168⟩,⟨Z3324,Z7764,Z3324,Z3324⟩⟩,⟨⟨Z475,(R (R Z5202 u22 22) u86 86),Z475,Z475⟩,⟨(R (R Z1441 u76 76) u90 90),Z6818,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2366,(R (R Z7291 u82 82) u116 116),Z2366,Z2366⟩,Z3637⟩,⟨⟨Z714,(R (R (R Z5336 u22 22) u86 86) u90 90),Z714,Z714⟩,⟨(R u36 Z1771 36),(R Z6946 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2664 36),(R Z7530 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4898,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R Z5805 u102 102),Z986,Z986⟩,⟨Z2044,Z7098,Z2044,Z2044⟩,⟨(R u44 Z3091 44),(R Z7664 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5045 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,Z6738,Z1300,Z1300⟩,⟨Z2230,(R (R Z7207 u82 82) u88 88),Z2230,Z2230⟩,⟨Z3418,(R Z7805 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z512,Z5244,Z512,Z512⟩,⟨(R (R Z1497 u95 95) u125 125),Z6837,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7382,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3759⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1824 36),Z6971,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2775 u22 22),(R Z7550 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4935 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1075,Z5836,Z1075,Z1075⟩,⟨Z2104,Z7118,Z2104,Z2104⟩,⟨(R Z3200 u64 64),(R Z7694 u116 116),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z383,(R (R (R Z5079 u22 22) u86 86) u102 102),Z383,Z383⟩,⟨Z1366,(R Z6757 u82 82),Z1366,Z1366⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z7226 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3500,Z7839,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),Z5295,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6867,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z7488,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),(R (R Z5415 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,Z6997,Z1873,Z1873⟩,⟨Z2863,Z7587,Z2863,Z2863⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4796 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z5562 u90 90),Z927,Z927⟩,⟨Z1938,(R Z7041 u82 82),Z1938,Z1938⟩,⟨(R u113 Z2947 113),Z7617,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4972 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z6089 u116 116),Z1201,Z1201⟩,⟨Z2146,Z7156,Z2146,Z2146⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7738 u116 116),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z5177,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,(R Z6802 u88 88),Z1407,Z1407⟩,⟨Z2352,(R Z7263 u82 82),Z2352,Z2352⟩,Z3593⟩,⟨⟨Z694,(R (R Z5323 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6903 u82 82) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7513 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4872 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,Z5740,Z973,Z973⟩,⟨Z2030,(R Z7084 u88 88),Z2030,Z2030⟩,⟨(R Z3015 u90 90),Z7645,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5025 u76 76) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,Z6724,Z1287,Z1287⟩,⟨Z2172,(R Z7181 u82 82),Z2172,Z2172⟩,⟨Z3328,Z7768,Z3328,Z3328⟩⟩,⟨⟨Z482,Z5211,Z482,Z482⟩,⟨(R (R Z1446 u76 76) u90 90),Z6822,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2378,(R Z7310 u88 88),Z2378,Z2378⟩,Z3661⟩,⟨⟨Z718,(R (R Z5341 u22 22) u86 86),Z718,Z718⟩,⟨Z1785,(R Z6950 u88 88),Z1785,Z1785⟩,⟨Z2669,(R (R Z7536 u88 88) u116 116),Z2669,Z2669⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R Z5812 u102 102),Z990,Z990⟩,⟨(R u36 Z2048 36),Z7105,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3125 63),Z7671,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5053 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1304,(R Z6745 u116 116),Z1304,Z1304⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z7213 u82 82) u88 88),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3458,(R Z7816 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),Z5264,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,Z6844,Z1503,Z1503⟩,⟨(R u128 Z2494 128),Z7397,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3769⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z6976,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2779 u22 22),(R (R Z7561 u88 88) u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4939 u22 22) u76 76) u86 86),Z179,Z179⟩,⟨Z1141,Z5848,Z1141,Z1141⟩,⟨Z2109,Z7124,Z2109,Z2109⟩,⟨(R u128 Z3216 128),(R Z7702 u116 116),(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z394,(R (R Z5086 u22 22) u86 86),Z394,Z394⟩,⟨Z1381,(R Z6763 u82 82),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7230 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3524,(R Z7850 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z646 79),Z5301,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6879,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z7494 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3837⟩,⟨⟨(R u79 Z792 79),Z5456,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z7002,Z1911,Z1911⟩,⟨Z2878,(R Z7594 u116 116),Z2878,Z2878⟩,(R (R Z4737 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R Z5569 u90 90),Z948,Z948⟩,⟨Z1942,(R Z7046 u82 82),Z1942,Z1942⟩,⟨Z2972,Z7629,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z239 65),(R Z4980 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),Z6447,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2150 44),(R Z7167 u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7746,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u65 Z447 65),Z5189,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z6808,Z1411,Z1411⟩,⟨Z2358,(R Z7274 u82 82),Z2358,Z2358⟩,Z3614⟩,⟨⟨Z703,(R (R (R Z5327 u22 22) u86 86) u90 90),Z703,Z703⟩,⟨Z1712,(R Z6907 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z7520 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5792 u102 102),Z977,Z977⟩,⟨(R u36 Z2035 36),(R Z7088 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3023 63),Z7651,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5032 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1292,Z6730,Z1292,Z1292⟩,⟨Z2182,(R Z7190 u82 82),Z2182,Z2182⟩,⟨Z3352,(R Z7784 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z492,Z5220,Z492,Z492⟩,⟨Z1470,Z6828,Z1470,Z1470⟩,⟨Z2387,Z7322,Z2387,Z2387⟩,Z3697⟩,⟨⟨Z722,(R (R Z5362 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1813 u100 100),(R Z6955 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7540 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4918 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5820,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2066,Z7109,Z2066,Z2066⟩,⟨Z3177,Z7683,Z3177,Z3177⟩⟩,⟨⟨Z349,Z5069,Z349,Z349⟩,⟨Z1308,(R Z6749 u82 82),Z1308,Z1308⟩,⟨(R u44 Z2245 44),(R Z7217 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3467,Z7822,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),(R Z5278 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z6848,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z7412,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3794⟩,⟨⟨(R u15 Z760 15),(R (R Z5400 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6981,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7565 u88 88) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5858,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2116,Z7128,Z2116,Z2116⟩,⟨Z3220,Z7714,Z3220,Z3220⟩⟩,⟨⟨(R Z402 u88 88),(R Z5110 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6778,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u44 Z2261 44),(R Z7237 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3546⟩,⟨⟨(R u79 Z657 79),Z5306,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6883,Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R Z7500 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5462,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R Z7013 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2885 u64 64),Z7601,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u22 22),Z5506,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1930,(R Z7024 u116 116),Z1930,Z1930⟩,⟨(R u49 Z2917 49),Z7608,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1188,Z5870,Z1188,Z1188⟩,⟨Z2136,Z7136,Z2136,Z2136⟩,⟨(R u63 Z3237 63),(R Z7727 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z408 1),Z5145,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z6793 u88 88),Z1400,Z1400⟩,⟨Z2326,(R Z7246 u82 82),Z2326,Z2326⟩,Z3563⟩,⟨⟨Z671,Z5311,Z671,Z671⟩,⟨Z1644,Z6890,Z1644,Z1644⟩,⟨(R u49 Z2542 49),(R Z7505 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z4822 u90 90),Z35,Z35⟩,⟨Z964,Z5660,Z964,Z964⟩,⟨Z2004,Z7056,Z2004,Z2004⟩,⟨Z2989,Z7636,Z2989,Z2989⟩⟩,⟨⟨(R Z268 u22 22),(R Z5006 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,(R Z6717 u88 88),Z1260,Z1260⟩,⟨Z2155,Z7172,Z2155,Z2155⟩,⟨Z3318,(R Z7756 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z5197 u22 22) u86 86),Z459,Z459⟩,⟨Z1427,(R Z6815 u116 116),Z1427,Z1427⟩,⟨Z2363,(R (R Z7287 u82 82) u116 116),Z2363,Z2363⟩,Z3619⟩,⟨⟨Z709,(R (R (R Z5333 u22 22) u86 86) u90 90),Z709,Z709⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6929 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2606 49),(R Z7527 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4891,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,(R Z5800 u102 102),Z983,Z983⟩,⟨(R u36 Z2041 36),(R Z7094 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3080,Z7659,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z317 15),(R Z5039 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1297,Z6735,Z1297,Z1297⟩,⟨(R Z2188 u108 108),(R (R Z7204 u82 82) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3397,(R Z7800 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5236,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),Z6833,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2400 u102 102),Z7377,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3739⟩,⟨⟨(R u15 Z732 15),(R (R Z5370 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z6968 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R Z7546 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4928 u76 76) u102 102),Z141,Z141⟩,⟨(R Z1071 u86 86),Z5833,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2081 u100 100),(R Z7115 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3197,Z7688,Z3197,Z3197⟩⟩,⟨⟨Z370,(R (R (R Z5074 u22 22) u86 86) u90 90),Z370,Z370⟩,⟨Z1356,(R Z6754 u82 82),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z7223 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3495,(R Z7831 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u44 Z581 44),Z5288,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1529,(R Z6860 u116 116),Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z7458 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3823⟩,⟨⟨(R u15 Z765 15),(R (R Z5412 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1837 36),Z6990,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2826 63),Z7584,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4393 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4788 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),(R (R Z5552 u90 90) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,Z7036,Z1934,Z1934⟩,⟨(R u49 Z2932 49),Z7614,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4963 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,(R Z6019 u116 116),Z1192,Z1192⟩,⟨(R u44 Z2140 44),Z7151,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u128 (R u127 Z3291 127) 128),(R Z7731 u116 116),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5164 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1404,(R Z6797 u88 88),Z1404,Z1404⟩,⟨Z2349,(R Z7256 u82 82),Z2349,Z2349⟩,Z3579⟩,⟨⟨Z689,(R (R (R Z5318 u22 22) u86 86) u102 102),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6900,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z7510 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4856,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5728,Z970,Z970⟩,⟨(R (R Z2027 u111 111) u119 119),Z7071,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3012,Z7642,Z3012,Z3012⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z5021 u76 76) u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1283 u90 90),Z6721,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,(R Z7177 u82 82),Z2169,Z2169⟩,⟨Z3325,Z7765,Z3325,Z3325⟩⟩,⟨⟨Z478,(R (R Z5204 u22 22) u86 86),Z478,Z478⟩,⟨(R (R Z1443 u76 76) u90 90),Z6819,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2367,(R Z7292 u82 82),Z2367,Z2367⟩,Z3639⟩,⟨⟨Z715,(R (R (R Z5337 u22 22) u86 86) u90 90),Z715,Z715⟩,⟨(R u36 Z1773 36),(R Z6947 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2665,(R Z7532 u88 88),Z2665,Z2665⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4900,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,(R Z5807 u102 102),Z987,Z987⟩,⟨Z2045,Z7099,Z2045,Z2045⟩,⟨(R Z3093 u64 64),Z7665,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5046 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1301,Z6739,Z1301,Z1301⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z7208 u82 82) u88 88),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3420,(R Z7812 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z517 15),Z5245,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6838,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2454,(R Z7385 u116 116),Z2454,Z2454⟩,Z3762⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1825 36),Z6972,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2776 u22 22),(R Z7551 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,(R (R Z4286 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4936 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1129,Z5839,Z1129,Z1129⟩,⟨Z2105,Z7119,Z2105,Z2105⟩,⟨(R Z3201 u64 64),Z7695,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z386,(R (R Z5081 u22 22) u86 86),Z386,Z386⟩,⟨Z1369,(R Z6760 u82 82),Z1369,Z1369⟩,⟨(R u44 Z2254 44),(R Z7227 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3506,(R Z7841 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z630 15),Z5296,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1549 u90 90),Z6868,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2529 113),(R Z7489 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3830⟩,⟨⟨(R u79 Z786 79),(R (R Z5416 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,(R Z6998 u116 116),Z1894,Z1894⟩,⟨Z2871,Z7588,Z2871,Z2871⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4797 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z5563 u90 90),Z936,Z936⟩,⟨Z1939,(R Z7042 u82 82),Z1939,Z1939⟩,⟨(R u113 Z2958 113),(R Z7620 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4973 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,(R Z6091 u116 116),Z1202,Z1202⟩,⟨(R u44 Z2147 44),Z7157,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7741,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u65 Z440 65),Z5179,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z6803 u88 88) u116 116),Z1408,Z1408⟩,⟨Z2354,(R Z7264 u82 82),Z2354,Z2354⟩,Z3595⟩,⟨⟨Z695,(R (R Z5324 u22 22) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6904 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7515 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4873 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5747,Z974,Z974⟩,⟨(R u36 Z2031 36),(R Z7085 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z3016 u90 90),Z7648,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5026 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1289,Z6727,Z1289,Z1289⟩,⟨Z2179,(R (R Z7185 u82 82) u116 116),Z2179,Z2179⟩,⟨Z3342,(R Z7779 u116 116),Z3342,Z3342⟩⟩,⟨⟨Z483,(R Z5213 u102 102),Z483,Z483⟩,⟨Z1447,Z6825,Z1447,Z1447⟩,⟨Z2380,(R Z7313 u88 88),Z2380,Z2380⟩,Z3665⟩,⟨⟨Z719,(R (R Z5348 u22 22) u86 86),Z719,Z719⟩,⟨Z1791,(R Z6951 u88 88),Z1791,Z1791⟩,⟨Z2700,(R Z7537 u88 88),Z2700,Z2700⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4910 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z5813 u102 102),Z1004,Z1004⟩,⟨(R u36 Z2049 36),Z7106,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3127 63),Z7672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5064 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1305,Z6746,Z1305,Z1305⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7214 u82 82) u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3460,Z7817,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),Z5265,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z6845 u116 116),Z1504,Z1504⟩,⟨Z2495,(R Z7399 u88 88),Z2495,Z2495⟩,Z3771⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6978,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2800 u102 102),(R Z7562 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1154,Z5849,Z1154,Z1154⟩,⟨Z2110,(R Z7125 u116 116),Z2110,Z2110⟩,⟨(R u128 Z3217 128),(R Z7709 u116 116),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z397,(R (R Z5087 u22 22) u86 86),Z397,Z397⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z6765 u88 88),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u44 Z2258 44),(R Z7231 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3525,Z7851,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z647 79),Z5302,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6880,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z7495 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3842⟩,⟨⟨(R u79 Z793 79),Z5458,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),(R Z7006 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u64 64),Z7595,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R Z5577 u90 90),Z949,Z949⟩,⟨Z1943,(R (R Z7050 u82 82) u116 116),Z1943,Z1943⟩,⟨Z2978,(R Z7630 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z244,(R (R Z4982 u76 76) u102 102),Z244,Z244⟩,⟨Z1235,(R Z6589 u116 116),Z1235,Z1235⟩,⟨(R u44 Z2151 44),Z7168,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7751 u116 116),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u65 Z449 65),Z5190,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z6809,Z1412,Z1412⟩,⟨Z2359,(R (R Z7275 u82 82) u116 116),Z2359,Z2359⟩,Z3615⟩,⟨⟨Z704,(R (R (R Z5328 u22 22) u86 86) u90 90),Z704,Z704⟩,⟨Z1737,(R Z6908 u82 82),Z1737,Z1737⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7521 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z979,(R Z5793 u102 102),Z979,Z979⟩,⟨(R u36 Z2036 36),(R Z7089 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3025 63),Z7653,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5033 u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1293,(R Z6731 u82 82),Z1293,Z1293⟩,⟨(R Z2183 u108 108),(R Z7191 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3357,(R Z7791 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z503,(R Z5222 u90 90),Z503,Z503⟩,⟨Z1478,Z6829,Z1478,Z1478⟩,⟨Z2393,Z7331,Z2393,Z2393⟩,Z3701⟩,⟨⟨Z723,(R (R (R Z5364 u22 22) u86 86) u102 102),Z723,Z723⟩,⟨(R Z1814 u100 100),(R (R Z6956 u88 88) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R Z7542 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z5825,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7110,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3182,Z7684,Z3182,Z3182⟩⟩,⟨⟨Z353,Z5070,Z353,Z353⟩,⟨Z1310,(R (R Z6750 u82 82) u88 88),Z1310,Z1310⟩,⟨(R u44 Z2246 44),(R Z7218 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3488,(R Z7827 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z562 u76 76),(R Z5281 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1512,Z6849,Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z7413,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3797⟩,⟨⟨(R u15 Z761 15),(R (R Z5401 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6982,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7566 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4945 u22 22) u76 76) u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5859,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2131,Z7131,Z2131,Z2131⟩,⟨Z3221,(R Z7715 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R Z403 u88 88),(R Z5111 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1394,Z6784,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7239 u82 82),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3547⟩,⟨⟨(R u79 Z658 79),Z5307,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u64 64),(R Z6884 u82 82),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2537 113),(R Z7501 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5478 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,Z7014,Z1925,Z1925⟩,⟨(R u128 Z2899 128),(R Z7602 u116 116),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22469 ok22469)
