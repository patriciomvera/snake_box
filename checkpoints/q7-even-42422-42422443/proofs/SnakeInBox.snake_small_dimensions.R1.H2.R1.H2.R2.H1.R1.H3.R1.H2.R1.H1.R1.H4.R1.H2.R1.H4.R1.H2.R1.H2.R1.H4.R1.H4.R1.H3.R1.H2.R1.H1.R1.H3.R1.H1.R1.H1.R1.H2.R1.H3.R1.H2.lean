import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s30936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 10847144912192706764806) (lf 122609640030244) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916741) (lf 1044916484390043668) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 7748515317645549535288) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5033517067) (lf 6715398561528040243240) (lf 5033517067) (lf 5033517067)) (node (lf 1369155862660497448) (lf 1044940129527726140) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725718605853) (lf 9002956945263654748180) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672121417788)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 765686706262540296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 891820483057057828) (lf 7315693605) (lf 7315693605)) (lf 3260675)) (node (node (lf 85837127537679366701088780) (lf 860268902083624972) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1486246157188972619) (lf 9002677717688710758412) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980484331) (lf 1062947375842476080) (lf 16980484331) (lf 16980484331)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 105014769352746) (lf 57728185999397) (lf 57728185999397)) (node (lf 9003002017000365523092) (lf 891794094777827348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 9003056046445689634876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094371930122) (lf 116559507521576) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7852204083) (lf 990900782491205702) (lf 7852204083) (lf 7852204083)) (node (lf 139103322218653) (lf 134148203528228) (lf 139103322218653) (lf 139103322218653)) (lf 139104664395965)) (node (node (lf 85771907383428) (lf 131956025983066) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 1062924286098194440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577798375) (lf 1098993765584617508) (lf 16577798375) (lf 16577798375)) (lf 3375385)) (node (node (lf 103914386137229) (lf 1099000914021089292) (lf 103914386137229) (lf 103914386137229)) (node (lf 16040714439) (lf 765688905688498188) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 1044938474622779440) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (node (lf 1342130966160039946) (lf 120959097602096) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16711950551) (lf 7231952420594004721684) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 9002920943954426413126) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 8855274920576303972398) (lf 9731956871) (lf 9731956871)) (node (lf 7852040213) (lf 1044956072647655516) (lf 7852040213) (lf 7852040213)) (node (lf 1843297) (lf 108856349163556) (lf 1843297) (lf 1843297)) (lf 2105583)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 8117396129536604045320) (lf 1564855) (lf 1564855)) (node (lf 132506789388457) (lf 1098987168514752550) (lf 132506789388457) (lf 132506789388457)) (lf 3522847)) (node (node (lf 1319067) (lf 882810540257738772) (lf 1319067) (lf 1319067)) (node (lf 12470512453668972429395) (lf 8117396131735627300876) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1990771) (lf 1098989367538040880) (lf 1990771) (lf 1990771)) (lf 3490135))) (node (node (node (lf 139273) (lf 100066027552796) (lf 139273) (lf 139273)) (node (lf 129754989936780) (lf 1098983324385181746) (lf 129754989936780) (lf 129754989936780)) (node (lf 138003542139083) (lf 7748515297854340235284) (lf 138003542139083) (lf 138003542139083)) (lf 16980599003)) (node (node (lf 9731956877) (lf 117659958689846) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 666607514057605128) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 846777889042399268) (lf 942187) (lf 942187)) (lf 8658067553)) (node (node (lf 10537361547) (lf 1004396184519131144) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 9003001974662858768392) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 8117450191423830261802) (lf 15906726091) (lf 15906726091)) (lf 3359023)) (node (node (lf 270365) (lf 105014769303588) (lf 270365) (lf 270365)) (node (lf 1089988771796639890) (lf 801722100888141844) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8389599349) (lf 8117414167024857743410) (lf 8389599349) (lf 8389599349)) (lf 3228003)))) (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 127558314950692) (lf 22542605918217) (lf 22542605918217)) (node (lf 134705007206611) (lf 6567806583544469602324) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 9002902921859335503928) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 100066832859176) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1004411581708681284) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556701) (lf 8707908119275567382548) (lf 68725718556701) (lf 68725718556701)) (lf 139105067245757)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 846751500763168776) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906709733) (lf 1062957271447273508) (lf 15906709733) (lf 15906709733)) (lf 3326211)) (node (node (lf 86322065875085) (lf 105012756086796) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519692063694858) (lf 801717702841630732) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1135039063399416036) (lf 891813885987192880) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 909832139498405930) (lf 57727649128457) (lf 57727649128457)) (node (lf 12618104422856248672278) (lf 1044916484390125588) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445950943288) (lf 9002902928456405270596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731940491) (lf 136350717116456) (lf 9731940491) (lf 9731940491)) (node (lf 3422855189) (lf 1099000917913403462) (lf 3422855189) (lf 3422855189)) (node (lf 9298167940976811344028) (lf 882798990016725028) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9445872513900345000124)) (node (node (lf 954848892909928580) (lf 138553498501216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 801715503818473480) (lf 8389107771) (lf 8389107771)) (node (lf 1108016365787996358) (lf 1099005860212703268) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3490073)) (node (node (lf 6936696433977169445004) (lf 122605478920212) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16175079631) (lf 846753699786522636) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 909834881834975280) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 134153237332016) (lf 15772016811) (lf 15772016811)) (node (lf 136354475983060) (lf 8560117993903508357140) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114361) (lf 9002956974950468698186) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706443) (lf 123156980039726) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 1099000919389798492) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 127550328537124) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 1261025489326342152) (lf 138555109113976) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1459221260487139332) (lf 7305757404690416893960) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1080992019110461608) (lf 1044956066809085990) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309861)) (node (node (lf 1826977) (lf 909832138022010900) (lf 1826977) (lf 1826977)) (node (lf 12470512453668972421138) (lf 9002857861673805905932) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7718199347) (lf 1098993765584617520) (lf 7718199347) (lf 7718199347)) (lf 3277149))) (node (node (node (lf 92918464454789) (lf 116558702215196) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189316623) (lf 1004410481391730744) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407790235) (lf 7453376399873705295892) (lf 138003407790235) (lf 138003407790235)) (lf 16846250203)) (node (node (lf 10805715085) (lf 113262180548666) (lf 10805715085) (lf 10805715085)) (node (lf 991289) (lf 6567707497755597504520) (lf 991289) (lf 991289)) (node (lf 1990885) (lf 945857082320945188) (lf 1990885) (lf 1990885)) (lf 17249050873)) (node (node (lf 14698111123) (lf 1004406080123928584) (lf 14698111123) (lf 14698111123)) (node (lf 117661570228358) (lf 666609713080860684) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846250187) (lf 7748542331546732412970) (lf 16846250187) (lf 16846250187)) (lf 3424565)) (node (node (lf 794657) (lf 122607492284452) (lf 794657) (lf 794657)) (node (lf 51132995625029) (lf 891794094777729044) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 9002920932959310135346) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 134155384815652) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832804037) (lf 8117333085738890510356) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 9003002001051137835064) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624369291) (lf 102265856147496) (lf 13624369291) (lf 13624369291)) (node (lf 102266796662930) (lf 1004423676336767044) (lf 102266796662930) (lf 102266796662930)) (node (lf 12839492374438441811996) (lf 3221536804) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085)) (node (node (lf 1946329107) (lf 131955623329876) (lf 1946329107) (lf 1946329107)) (node (lf 138001394393243) (lf 990866690986508296) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 1098987168514752548) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 121506572230797) (lf 882810539720867852) (lf 121506572230797) (lf 121506572230797)) (node (lf 128657491845258) (lf 909804095509135372) (lf 128657491845258) (lf 128657491845258)) (node (lf 7449960495) (lf 1044936275599491120) (lf 7449960495) (lf 7449960495)) (lf 3375433))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (node (lf 15570763945) (lf 1098983323848310826) (lf 15570763945) (lf 15570763945)) (node (lf 14430134423) (lf 6936777493816350752788) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710125199416) (lf 8560235113882099269700) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537279629) (lf 8855401018067335692328) (lf 10537279629) (lf 10537279629)) (node (lf 4094107669) (lf 1044957722653294666) (lf 4094107669) (lf 4094107669)) (node (lf 794719) (lf 990885382684229668) (lf 794719) (lf 794719)) (lf 1056891)) (node (node (lf 188423) (lf 119860592590926) (lf 188423) (lf 188423)) (node (lf 16980091067) (lf 891787497708060680) (lf 16980091067) (lf 16980091067)) (node (lf 8121098345) (lf 108856349163558) (lf 8121098345) (lf 8121098345)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 122605479002132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16107962574) (lf 990868890009862156) (lf 16107962574) (lf 16107962574)) (node (lf 132507192107241) (lf 1062957271447273520) (lf 132507192107241) (lf 132507192107241)) (lf 3227987))) (node (node (node (lf 13355835527) (lf 136349106503696) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 1004406082942500914) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1794139) (lf 7305757411287486660628) (lf 1794139) (lf 1794139)) (node (lf 16712016057) (lf 8560280157574954451026) (lf 16712016057) (lf 16712016057))) (node (node (lf 7600842263877932630150) (lf 116559910174766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1099008064269221996) (lf 135802102669491) (lf 135802102669491)) (node (lf 2105569) (lf 846774590507466788) (lf 2105569) (lf 2105569)) (lf 2023647)) (node (node (lf 1261038684136964104) (lf 122605479125012) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 15302434948) (lf 7748515291257270468616) (lf 15302434948) (lf 15302434948)) (node (lf 1925227) (lf 882798990016774186) (lf 1925227) (lf 1925227)) (lf 3227943)) (node (node (lf 1826971) (lf 1004423673115541524) (lf 1826971) (lf 1826971)) (node (lf 133605361361107) (lf 8560235083095773691916) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662515) (lf 1062977062656868400) (lf 16443662515) (lf 16443662515)) (lf 3408225))) (node (node (node (lf 92368171745412) (lf 136349911810076) (lf 92368171745412) (lf 92368171745412)) (node (lf 130854635823274) (lf 990896933730746424) (lf 130854635823274) (lf 130854635823274)) (node (lf 9224371956933029609626) (lf 9002902902068126203924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2072701)) (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475176) (lf 7305577260705321746440) (lf 136351858475176) (lf 136351858475176)) (node (lf 133056612319460) (lf 1098979471933243428) (lf 133056612319460) (lf 133056612319460)) (lf 17249018081)) (node (node (lf 8043618171440365453450) (lf 1004418174752014344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047012421) (lf 6936642381429482881036) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314408036) (lf 9002920928561263624234) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506487)) (node (node (lf 15100813457) (lf 105015977410596) (lf 15100813457) (lf 15100813457)) (node (lf 46734814781461) (lf 1044916484390027284) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 9003056040948131495986) (lf 139104933028069) (lf 139104933028069)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 122609103093798) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295802005) (lf 801722100888240148) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 8560181066288524214332) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559947) (lf 123156577386536) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322962) (lf 1098986074036666436) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733455517) (lf 111055640772644) (lf 121510733455517) (lf 121510733455517)) (lf 141304224653501)) (node (node (lf 696341) (lf 131955757547606) (lf 696341) (lf 696341)) (node (lf 138001260044443) (lf 74770012225544) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 1062960569982205988) (lf 7047274567) (lf 7047274567)) (lf 3375377)) (node (node (lf 121506840682645) (lf 1044940126306500620) (lf 121506840682645) (lf 121506840682645)) (node (lf 12322920488879339913230) (lf 1062926485121433612) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 891816085010481200) (lf 16175194319) (lf 16175194319)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 100065222246416) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 105015977410608) (lf 127555698237576) (lf 127555698237576)) (node (lf 118211661586583) (lf 8560090972305744085012) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130793) (lf 9003002007648207601732) (lf 16712130793) (lf 16712130793))) (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (node (lf 7852204053) (lf 1004423677276291154) (lf 7852204053) (lf 7852204053)) (node (lf 1843423) (lf 97859890708516) (lf 1843423) (lf 1843423)) (lf 974959)) (node (node (lf 12282159251) (lf 136353669906516) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1098953083654111240) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1044936275599491110) (lf 136905372803303) (lf 136905372803303)) (lf 3522845)) (node (node (lf 221207) (lf 860288693830090772) (lf 221207) (lf 221207)) (node (lf 16107962512) (lf 9002812825677532119052) (lf 16107962512) (lf 16107962512)) (node (lf 16175177961) (lf 1098987168514752560) (lf 16175177961) (lf 16175177961)) (lf 3391829))) (node (node (node (lf 1140924423) (lf 7822176177757792567324) (lf 1140924423) (lf 1140924423)) (node (lf 15906349197) (lf 990896933328093234) (lf 15906349197) (lf 15906349197)) (node (lf 104576584825608357357961242) (lf 8560136008302017871892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 9003056064037875679324) (lf 8389615675) (lf 8389615675))) (node (node (lf 26939175837705) (lf 123157516910646) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287310998) (lf 7231754255613330292744) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 876645) (lf 990889780730806308) (lf 876645) (lf 876645)) (lf 9445859000902036996286)) (node (node (lf 6107144219) (lf 666607518017028104) (lf 6107144219) (lf 6107144219)) (node (lf 5839118407) (lf 9002920909869565952008) (lf 5839118407) (lf 5839118407)) (node (lf 8255266859) (lf 7453313361573549899818) (lf 8255266859) (lf 8255266859)) (lf 3195179)) (node (node (lf 1564815) (lf 1062972117538930708) (lf 1564815) (lf 1564815)) (node (lf 133605092909203) (lf 9003056020057410568204) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 8117396152626348228658) (lf 16846315699) (lf 16846315699)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 123155772080156) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688745) (lf 1098983324787834936) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 8707773011286746021908) (lf 68725987057755) (lf 68725987057755)) (lf 68727329235005)) (node (node (lf 5570453523) (lf 1687630) (lf 5570453523) (lf 5570453523)) (node (lf 16644513960) (lf 8559955857719852957704) (lf 16644513960) (lf 16644513960)) (node (lf 7047258181) (lf 990895278289027108) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 51129237020685) (lf 1098953083654234120) (lf 51129237020685) (lf 51129237020685)) (node (lf 180324605132808) (lf 7748299120674179547148) (lf 180324605132808) (lf 180324605132808)) (node (lf 1639378441399517284) (lf 828760191729549360) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440955)) (node (node (lf 56627600613383) (lf 108864469516324) (lf 56627600613383) (lf 56627600613383)) (node (lf 64327672045589) (lf 846758097832951828) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 8117414170323392626744) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 120959097602084) (lf 1384489) (lf 1384489)) (node (lf 16443416787) (lf 1062930883167961108) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982748884) (lf 8560172056890246201400) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9597722763) (lf 6862972514117985091624) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 1044957721713770556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057749) (lf 8560280123490093989908) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792886373586534460)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 74770012209160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 945863679390810148) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 1004384090159480844) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486237360290619402) (lf 76968364376076) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175177957) (lf 1098976173398310960) (lf 16175177957) (lf 16175177957)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 860288695306485802) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 909808493555744788) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9003074060844199149628) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094170578948) (lf 119858042454056) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094058533) (lf 1004423676470984774) (lf 4094058533) (lf 4094058533)) (node (lf 139103053717661) (lf 93461709930532) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1098953083654029320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 1044956066809085988) (lf 15638257863) (lf 15638257863)) (lf 3408153)) (node (node (lf 121506572181645) (lf 105013292859412) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165199) (lf 6789167508031340363788) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1062952873400696880) (lf 16040911023) (lf 16040911023)) (lf 3359055))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965346314) (lf 122610311200816) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16711950549) (lf 7305739396888977145876) (lf 16711950549) (lf 16711950549)) (node (lf 141303956283577) (lf 9003002008747719229510) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745239183) (lf 1425454) (lf 11745239183) (lf 11745239183)) (node (lf 11363464596172407341076) (lf 1044957723861254236) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1585337444088922204) (lf 111055640854564) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105567)) (node (node (lf 963870385950048390) (lf 136354475212896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 8560117987306438590472) (lf 1564847) (lf 1564847)) (node (lf 136904835899561) (lf 1098989367538040870) (lf 136904835899561) (lf 136904835899561)) (lf 3178789)) (node (node (lf 1319063) (lf 1004410478975811604) (lf 1319063) (lf 1319063)) (node (lf 12470404365078758055954) (lf 8560117989505461846028) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852679251) (lf 990907372917112880) (lf 7852679251) (lf 7852679251)) (lf 3359067))) (node (node (node (lf 2751602697) (lf 102265050841116) (lf 2751602697) (lf 2751602697)) (node (lf 15839232140) (lf 1099000916571226162) (lf 15839232140) (lf 15839232140)) (node (lf 138003542139035) (lf 8117450179329202356244) (lf 138003542139035) (lf 138003542139035)) (lf 16980598971)) (node (node (lf 9731956873) (lf 131953610063926) (lf 9731956873) (lf 9731956873)) (node (lf 3825655849) (lf 666607514191822856) (lf 3825655849) (lf 3825655849)) (node (lf 1594336947366314084) (lf 882806686598234148) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8658034801)) (node (node (lf 12550643867) (lf 105012487651336) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 8707908112678497615880) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 8560172049193664806954) (lf 15906726059) (lf 15906726059)) (lf 3211569)) (node (node (lf 2214830097) (lf 122606955348004) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970819895442) (lf 828743699055018004) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8121131109) (lf 9002857882564526833714) (lf 8121131109) (lf 8121131109)) (lf 3260771)))) (node (node (node (node (lf 155659) (lf 3342709) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 129755190755364) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330785941) (lf 6789167512429386874900) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 9002956965054864048184) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 100066832859176) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 909834889686761540) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441861204) (lf 9003056024455457079316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139105067180253)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 882780298319003656) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 1098986069003108388) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 103914386186389) (lf 860285394758287372) (lf 103914386186389) (lf 103914386186389)) (node (lf 128657491869899) (lf 828739301008506892) (lf 128657491869899) (lf 128657491869899)) (node (lf 1957999) (lf 909828284765110320) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 1004423674591936554) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248573974) (lf 1062930883168043028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515448) (lf 8117477227315245695044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537246859) (lf 138549740404776) (lf 10537246859) (lf 10537246859)) (node (lf 7852154917) (lf 1004418179181199434) (lf 7852154917) (lf 7852154917)) (node (lf 1135030266232520860) (lf 891806189405683748) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513899808129212)) (node (node (lf 116558702747780) (lf 136355548954736) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 828737101985349640) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 1099008059235991588) (lf 1908841) (lf 1908841)) (lf 3522841)) (node (node (lf 8117288054694580748428) (lf 860280997248581652) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15101190289) (lf 882782497342357516) (lf 15101190289) (lf 15101190289)) (node (lf 62129722695729) (lf 945863679390810160) (lf 62129722695729) (lf 62129722695729)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 860288695843356722) (lf 12550758539) (lf 12550758539)) (node (lf 16644751572) (lf 8707691946493453205524) (lf 16644751572) (lf 16644751572)) (node (lf 17249018089) (lf 9003002010946742485066) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745222791) (lf 131953073193006) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 1062977070374420584) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922144) (lf 129749620228132) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2056415)) (node (node (lf 1261038684136980500) (lf 8265105228598277226574) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 125908377182341) (lf 8117414143935113560072) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425576) (lf 1099005860212703270) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326245)) (node (node (lf 1269911) (lf 1004413777510744084) (lf 1269911) (lf 1269911)) (node (lf 120410953392339) (lf 8117450174931155845132) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 1044956066809086000) (lf 16577896691) (lf 16577896691)) (lf 3293533))) (node (node (node (lf 756683911430455428) (lf 117658213859356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943849737030778894) (lf 891817741928415288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029675210) (lf 8117459186528457113620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16846250171)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (node (lf 8120639529) (lf 6789068426640514777096) (lf 8120639529) (lf 8120639529)) (node (lf 1925351) (lf 990893079265738788) (lf 1925351) (lf 1925351)) (lf 17249050865)) (node (node (lf 12550627467) (lf 882810539452432392) (lf 12550627467) (lf 12550627467)) (node (lf 126457663250566) (lf 666609713886167052) (lf 126457663250566) (lf 126457663250566)) (node (lf 16846250155) (lf 8117477213021594533930) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 6509830161) (lf 101159298072612) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 909808493555646484) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 9002956961756329164850) (lf 139104933028083) (lf 139104933028083)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 105015306240038) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443482325) (lf 8560054943508725055508) (lf 16443482325) (lf 16443482325)) (node (lf 16712130775) (lf 7305793462074738245692) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624500363) (lf 1376296) (lf 13624500363) (lf 13624500363)) (node (lf 133053390700723) (lf 1044942878508122180) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103322218715) (lf 101158828163108) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719069)) (node (node (lf 237589) (lf 136353669906516) (lf 237589) (lf 237589)) (node (lf 102816351084699) (lf 1044909887320260616) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 945866977925742628) (lf 16443547845) (lf 16443547845)) (lf 3260685)) (node (node (lf 121508719730843) (lf 891817738975625228) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173398212746) (lf 945832893064970252) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449731119) (lf 1062950674377408560) (lf 7449731119) (lf 7449731119)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (node (lf 15570641032) (lf 1099000916034355242) (lf 15570641032) (lf 15570641032)) (node (lf 16577650887) (lf 7231925398996240449556) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 9002956971651933814852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537246853) (lf 8265123222106065813544) (lf 10537246853) (lf 10537246853)) (node (lf 7852236857) (lf 1062960575552520266) (lf 7852236857) (lf 7852236857)) (node (lf 778331) (lf 1044928579017981988) (lf 778331) (lf 778331)) (lf 1056887)) (node (node (lf 450583) (lf 119860995244116) (lf 450583) (lf 450583)) (node (lf 139100906021021) (lf 945830694041813000) (lf 139100906021021) (lf 139100906021021)) (node (lf 7584161833) (lf 127550328537126) (lf 7584161833) (lf 7584161833)) (lf 3440925)) (node (node (lf 8117414157133615890572) (lf 860285395295158292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15034073232) (lf 1044912086343614476) (lf 15034073232) (lf 15034073232)) (node (lf 16175194349) (lf 1098986069003108400) (lf 16175194349) (lf 16175194349)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 12684976269) (lf 882810542271004722) (lf 12684976269) (lf 12684976269)) (node (lf 51133398278219) (lf 7453331363877431509012) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 9003002015344788996178) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 8265069182209072152622) (lf 1187857) (lf 1187857)) (node (lf 855785096552530070) (lf 5460866824533992112136) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843361) (lf 882803388063301668) (lf 1843361) (lf 1843361)) (lf 2023615)) (node (node (lf 1269787) (lf 860264503768612872) (lf 1269787) (lf 1269787)) (node (lf 125358554259588) (lf 8117450172732132589576) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315742795) (lf 909820588183650346) (lf 7315742795) (lf 7315742795)) (lf 3309863)) (node (node (lf 1237135) (lf 1044940126843371540) (lf 1237135) (lf 1237135)) (node (lf 120410819158163) (lf 9002956940865608237068) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 1099005860212703280) (lf 16577880275) (lf 16577880275)) (lf 3440993))) (node (node (node (lf 92368641532038) (lf 138548935098396) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 1044940129259290680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 7748542319452104507412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 70926889558109)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (node (lf 16644513974) (lf 7453151213295266594824) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 891816085010481188) (lf 1876069) (lf 1876069)) (lf 17248952545)) (node (node (lf 1286173) (lf 1004423672310235144) (lf 1286173) (lf 1286173)) (node (lf 4765294601) (lf 7231790286609372577804) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314408036) (lf 8117513241818613563434) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522871)) (node (node (lf 123156108116112) (lf 122608163455012) (lf 123156108116112) (lf 123156108116112)) (node (lf 64327135158293) (lf 1062930883167944724) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 9003074055346641010738) (lf 139104933028053) (lf 139104933028053)) (lf 3244397)))) (node (node (node (node (lf 80273610948740) (lf 3219847) (lf 80273610948740) (lf 80273610948740)) (node (lf 26940786647049) (lf 122610311200806) (lf 26940786647049) (lf 26940786647049)) (node (lf 16443416725) (lf 828743699055116308) (lf 16443416725) (lf 16443416725)) (node (lf 16577781975) (lf 9002902924058358759484) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887580933094851559428) (lf 131952670539816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4094107699) (lf 1099000917779185732) (lf 4094107699) (lf 4094107699)) (node (lf 139103053766813) (lf 120952453382180) (lf 139103053766813) (lf 139103053766813)) (lf 141304224522429)) (node (node (lf 5704491029) (lf 136353804124246) (lf 5704491029) (lf 5704491029)) (node (lf 7010609527555859234970) (lf 828737101985267720) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 1098989367538040868) (lf 7047274535) (lf 7047274535)) (lf 3440913)) (node (node (lf 103914654638221) (lf 1044957718492545036) (lf 103914654638221) (lf 103914654638221)) (node (lf 13893198023) (lf 1098955282677268492) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 909830483788398640) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 1179664) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 107764957872176) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 8707664924895688933396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 8707908145663846449220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301739535) (lf 8855256906177794457646) (lf 5301739535) (lf 5301739535)) (node (lf 4093943829) (lf 1044957723190165586) (lf 4093943829) (lf 4093943829)) (node (lf 1827035) (lf 101158828245028) (lf 1827035) (lf 1827035)) (lf 115457138689183988937637950)) (node (node (lf 14429642899) (lf 138552693194836) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 9002812823478508863496) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 945863679390810150) (lf 132506789404841) (lf 132506789404841)) (lf 3359007)) (node (node (lf 188431) (lf 1004403881905946644) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 6936804511016068513804) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 945866977925742640) (lf 17248952557) (lf 17248952557)) (lf 3359063))) (node (node (node (lf 1140924423) (lf 8043537106642709839900) (lf 1140924423) (lf 1140924423)) (node (lf 12617859212) (lf 1004423675128807474) (lf 12617859212) (lf 12617859212)) (node (lf 121510733439179) (lf 8707709960891962720276) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 9003074078436385194076) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 131953610063926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 7748263089678137262088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942181) (lf 1044932977064558628) (lf 942181) (lf 942181)) (lf 2105473)) (node (node (lf 6107389979) (lf 1004384089891045384) (lf 6107389979) (lf 6107389979)) (node (lf 5839052807) (lf 8117513223126915891208) (lf 5839052807) (lf 5839052807)) (node (lf 7181262891) (lf 9002839863767970807850) (lf 7181262891) (lf 7181262891)) (lf 3244331)) (node (node (lf 1826959) (lf 1098983322371915796) (lf 1826959) (lf 1826959)) (node (lf 133605361344659) (lf 9003074034455920082956) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 8560118010396182773810) (lf 16309182643) (lf 16309182643)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 136349911810076) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688721) (lf 1099000916973879352) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555816989) (lf 9002920916466635718676) (lf 53332555816989) (lf 53332555816989)) (lf 68726792364093)) (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8707529810309797806088) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1044938474622779428) (lf 7047258149) (lf 7047258149)) (lf 3195139)) (node (node (lf 51131384569877) (lf 1098983321566609416) (lf 51131384569877) (lf 51131384569877)) (node (lf 180326886850568) (lf 8117234002149041668108) (lf 180326886850568) (lf 180326886850568)) (node (lf 1639378441600868452) (lf 882803388063301680) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3506491)) (node (node (lf 10846928735012546469894) (lf 122608834625572) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 64327135043605) (lf 882786895388786708) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 8560136028093227171896) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3228021) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 122610311200804) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916693) (lf 1098959680723795988) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 8707746009480191049784) (lf 2023543) (lf 2023543))) (node (node (lf 10403029131) (lf 95668786282536) (lf 10403029131) (lf 10403029131)) (node (lf 1369155862660448272) (lf 1099000917242314812) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53332555767837) (lf 8707854076080038838292) (lf 53332555767837) (lf 53332555767837)) (lf 139105067245805)) (node (node (lf 14161207443) (lf 2031736) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 801715503818375176) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852564517) (lf 990899676335603748) (lf 7852564517) (lf 7852564517)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 105012755988492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486246156383641610) (lf 765688905285795852) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16980517101) (lf 846777889042399280) (lf 16980517101) (lf 16980517101)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 882810541734133802) (lf 31339370061833) (lf 31339370061833)) (node (lf 12618104422856248672326) (lf 945837291111579668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 7748524331441874059332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1206980094371930116) (lf 123156577386536) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094058517) (lf 1044957722384859206) (lf 4094058517) (lf 4094058517)) (node (lf 1135030266232520916) (lf 801734195516096548) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345131228)) (node (node (lf 116558702747794) (lf 131956428636256) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548349) (lf 7453250292487068925960) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 1098999263142838308) (lf 16040911047) (lf 16040911047)) (lf 3424537)) (node (node (lf 121508719730837) (lf 122605478903828) (lf 121508719730837) (lf 121508719730837)) (node (lf 16040714383) (lf 7453250294686092181516) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 1098981670956531760) (lf 16040714415) (lf 16040714415)) (lf 3408207))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 127556167467056) (lf 12550791339) (lf 12550791339)) (node (lf 136354475983060) (lf 7748461254658811691028) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114409) (lf 9003056051943247773766) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892722831) (lf 116559910174766) (lf 13892722831) (lf 13892722831)) (node (lf 11363716799950966112276) (lf 1062970471157170268) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1585320401457348640) (lf 115454224236580) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2105535)) (node (node (lf 3825377289) (lf 138553498501216) (lf 3825377289) (lf 3825377289)) (node (lf 1613893) (lf 9002839845076273135624) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 990907372917112870) (lf 136905372803241) (lf 136905372803241)) (lf 3195173)) (node (node (lf 1319055) (lf 891817739512496148) (lf 1319055) (lf 1319055)) (node (lf 12470512451469814947858) (lf 9002839847275296391180) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7852679219) (lf 1044950569250865200) (lf 7852679219) (lf 7852679219)) (lf 3391835))) (node (node (node (lf 335881) (lf 1277980) (lf 335881) (lf 335881)) (node (lf 1433647) (lf 1004406083345154104) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 8560172037099036901396) (lf 138003407855819) (lf 138003407855819)) (lf 16846315739)) (node (node (lf 88520417976457) (lf 8043708257722201391158) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 6272559592575707807752) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 891813885987192868) (lf 1892581) (lf 1892581)) (lf 8658034785)) (node (node (lf 14698127515) (lf 860288693024784392) (lf 14698127515) (lf 14698127515)) (node (lf 127007486173319) (lf 9003056017858387312648) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943819) (lf 7453376411968333201450) (lf 16040943819) (lf 16040943819)) (lf 3244337)) (node (node (lf 6509830173) (lf 12818186276) (lf 6509830173) (lf 6509830173)) (node (lf 1089990970954113170) (lf 846758097832935444) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121131093) (lf 9002893911361545863218) (lf 8121131093) (lf 8121131093)) (lf 3309923)))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31339370061863) (lf 129757338239012) (lf 31339370061863) (lf 31339370061863)) (node (lf 134704470319301) (lf 6936741465019331723284) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 8560280143281303289912) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624270987) (lf 7896026211044618059816) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 1004413780731969604) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839366271999406669852) (lf 9003074038853966594068) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 136353267253326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 891787497707962376) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241477) (lf 909835981346619428) (lf 15638241477) (lf 15638241477)) (lf 3178765)) (node (node (lf 121506572230805) (lf 860288693293219852) (lf 121506572230805) (lf 121506572230805)) (node (lf 119860593516682) (lf 846753699786424332) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211023) (lf 945857082320945200) (lf 7584211023) (lf 7584211023)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 1044940128319766570) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134471) (lf 1098959680723877908) (lf 14430134471) (lf 14430134471)) (node (lf 13872496543863466164280) (lf 9002920942854914785348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 8265096200508301541416) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852154901) (lf 1004423676739420234) (lf 7852154901) (lf 7852154901)) (node (lf 1135030266232471708) (lf 909820588183601188) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 846751500763267080) (lf 8389107741) (lf 8389107741)) (node (lf 7584161895) (lf 909820588183601190) (lf 7584161895) (lf 7584161895)) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 1004396185324437524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16174932113) (lf 891789696731316236) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 990899676335603760) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 119856431841296) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 1004403883919212594) (lf 15772115115) (lf 15772115115)) (node (lf 16644833494) (lf 9002839851673342902292) (lf 16644833494) (lf 16644833494)) (node (lf 141303956185273) (lf 9003056054142271029322) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892706439) (lf 136351119769646) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1099005865245966440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 134148203610148) (lf 1843421) (lf 1843421)) (lf 2056383)) (node (node (lf 1261038683465875464) (lf 8265123246295321624660) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 15302557893) (lf 8560136001704948105224) (lf 15302557893) (lf 15302557893)) (node (lf 1117024664621465768) (lf 1099008059235991590) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3162407)) (node (node (lf 1269903) (lf 1004418175557320724) (lf 1269903) (lf 1269903)) (node (lf 133605092925651) (lf 9002902897670079692812) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 1062970465587003440) (lf 16846332147) (lf 16846332147)) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 123155772080156) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 1004411580903374904) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 8560181044298291658772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16846119099)) (node (node (lf 720655664502898824) (lf 119859250413626) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297257) (lf 6936642379230459625480) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 1044936275599491108) (lf 1990887) (lf 1990887)) (lf 17249050849)) (node (node (lf 14698111115) (lf 1004410478170505224) (lf 14698111115) (lf 14698111115)) (node (lf 126458200121478) (lf 6567707499954620760076) (lf 126458200121478) (lf 126458200121478)) (node (lf 15772246187) (lf 8560199070791429079082) (lf 15772246187) (lf 15772246187)) (lf 3408183)) (node (node (lf 10805813393) (lf 105015708942372) (lf 10805813393) (lf 10805813393)) (node (lf 51132995624981) (lf 945837291111481364) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 8560280139982768406578) (lf 136905641320661) (lf 136905641320661)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 105015708942374) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832803989) (lf 8707628896098669903892) (lf 14832803989) (lf 14832803989)) (node (lf 16712130743) (lf 8117450201319434911804) (lf 16712130743) (lf 16712130743))) (node (node (lf 7453250302387237781643) (lf 113260972589096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053122240658) (lf 1044957722250641476) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709890977949) (lf 103358119854116) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719037)) (node (node (lf 5704491029) (lf 138552693194836) (lf 5704491029) (lf 5704491029)) (node (lf 138001260109995) (lf 1062924286098178056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1099008067021611204) (lf 990902974870536228) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 88521223348365) (lf 945860934504169484) (lf 88521223348365) (lf 88521223348365)) (node (lf 1695823) (lf 990868890009763852) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1098979471933243440) (lf 16175194347) (lf 16175194347)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237576) (lf 105015306240048) (lf 127555698237576) (lf 127555698237576)) (node (lf 14430036119) (lf 7305712375291212873748) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 8560280149878373056580) (lf 16712130805) (lf 16712130805))) (node (node (lf 702640716170477700) (lf 9298167911833444024360) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3825508373) (lf 1098989372571549770) (lf 3825508373) (lf 3825508373)) (node (lf 778327) (lf 1062942977795899428) (lf 778327) (lf 778327)) (lf 1007735)) (node (node (lf 712727) (lf 123159530176596) (lf 712727) (lf 712727)) (node (lf 16980091037) (lf 990866690986606600) (lf 16980091037) (lf 16980091037)) (node (lf 8121032745) (lf 1098976173398310950) (lf 8121032745) (lf 8121032745)) (lf 3473693)) (node (node (lf 270359) (lf 801722103908155412) (lf 270359) (lf 270359)) (node (lf 16107815056) (lf 1062926485121531916) (lf 16107815056) (lf 16107815056)) (node (lf 16175194345) (lf 990900775847247920) (lf 16175194345) (lf 16175194345)) (lf 3293523))) (node (node (node (lf 891795199122014343) (lf 92369446043676) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 15906349227) (lf 1004410480989077554) (lf 15906349227) (lf 15906349227)) (node (lf 67626206978123) (lf 7748479269057321205780) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 9003056058540317540434) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854093) (lf 1490998) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287311026) (lf 630578717038575624) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 17248821409) (lf 891810587452260388) (lf 17248821409) (lf 17248821409)) (lf 1958111)) (node (node (lf 1946378259) (lf 666607515869544456) (lf 1946378259) (lf 1946378259)) (node (lf 125358554259588) (lf 9002893888271801679880) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315742763) (lf 990885382684278826) (lf 7315742763) (lf 7315742763)) (lf 3326247)) (node (node (lf 1564823) (lf 1044957719029415956) (lf 1564823) (lf 1564823)) (node (lf 133604958691475) (lf 9003001976861882023948) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880243) (lf 1099008059235991600) (lf 16577880243) (lf 16577880243)) (lf 3473761))) (node (node (node (lf 92368641532036) (lf 116558702215196) (lf 92368641532036) (lf 92368641532036)) (node (lf 130854635823246) (lf 1044957721445335096) (lf 130854635823246) (lf 130854635823246)) (node (lf 1810525) (lf 8117477200926966628372) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (node (lf 136351858475176) (lf 7748299118475156291592) (lf 136351858475176) (lf 136351858475176)) (node (lf 7315726437) (lf 909830483788398628) (lf 7315726437) (lf 7315726437)) (lf 1157563659344281824)) (node (node (lf 15944730714125) (lf 1044957718224109576) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012361) (lf 7305577262904345001996) (lf 7047012361) (lf 7047012361)) (node (lf 1639371844329750628) (lf 9003056036550084984874) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359035)) (node (node (lf 1315106069458231300) (lf 107764957872164) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 64327672045637) (lf 1098959680723779604) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 7231970454783723536440) (lf 136905641205973) (lf 136905641205973)) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 134153237332006) (lf 57727649128485) (lf 57727649128485)) (node (lf 134705007206549) (lf 846758097833033748) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 8560280145480326545468) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 136350717116456) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825623077) (lf 1004413780866187334) (lf 3825623077) (lf 3825623077)) (node (lf 139103322218709) (lf 127550328455204) (lf 139103322218709) (lf 139103322218709)) (lf 139104664527069)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 990866690986524680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6912794663) (lf 990907372917112868) (lf 6912794663) (lf 6912794663)) (lf 3457297)) (node (node (lf 121506840682637) (lf 1062954524816015372) (lf 121506840682637) (lf 121506840682637)) (node (lf 16040714443) (lf 828739301008523276) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 945859281344233520) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (node (lf 1342104577880973322) (lf 108864469516336) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 15101255893) (lf 9002812830075578630164) (lf 15101255893) (lf 15101255893)) (node (lf 16712130745) (lf 9003056050843736145988) (lf 16712130745) (lf 16712130745))) (node (node (lf 5301985295) (lf 102266258800686) (lf 5301985295) (lf 5301985295)) (node (lf 7852236837) (lf 1098993770618060882) (lf 7852236837) (lf 7852236837)) (node (lf 1827031) (lf 103358119936036) (lf 1827031) (lf 1827031)) (lf 2105595)) (node (node (lf 12282159239) (lf 119861129461846) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 7453313342881852227592) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 990899676335603750) (lf 136904835915945) (lf 136904835915945)) (lf 3440927)) (node (node (lf 778263) (lf 860290892853379092) (lf 778263) (lf 778263)) (node (lf 50033618231379) (lf 7231952416195958210572) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952553) (lf 990902974870536240) (lf 17248952553) (lf 17248952553)) (lf 3424599))) (node (node (node (lf 73735) (lf 8264898035527627112476) (lf 73735) (lf 73735)) (node (lf 15839232170) (lf 1044940128856637490) (lf 15839232170) (lf 15839232170)) (node (lf 138003542139091) (lf 9002857866071852417044) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 9003074085033454960744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035244966473436872712) (lf 136351656640566) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1515577) (lf 8117197971152999383048) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1062947375842476068) (lf 876647) (lf 876647)) (lf 8658067577)) (node (node (lf 85232590957988797898440714) (lf 105012487553032) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 56630687883271) (lf 9002956938666584981512) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040960235) (lf 7453331375972059414570) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 8191210140627507527822) (lf 1099000914557960212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970954121427) (lf 765693303332306964) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9224480056519836713138) (lf 8707691962986127622194) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3162467))) (node (node (node (lf 5033271307) (lf 138548935098396) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 882810542942093372) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 8117513229723985657876) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792889672658419772)) (node (node (lf 10403094675) (lf 1753174) (lf 10403094675) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 9002677715489687502856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852630117) (lf 1062952873400696868) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 51131384569869) (lf 1098953083654496264) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 990889780730806320) (lf 139104396091627) (lf 139104396091627)) (lf 3522875)) (node (node (lf 10847144912193109426215) (lf 111063492804644) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12544308434414017740820) (lf 945837291111497748) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1135043461982863572) (lf 9002857885863061717048) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 127556167467044) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510330785989) (lf 765693303735009300) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 9002893914660080746552) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 95668786282536) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 891820491177246788) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 9003001981259928535060) (lf 68725987057693) (lf 68725987057693)) (lf 139105067245789)) (node (node (lf 12013756563) (lf 2064508) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 828737101985251336) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 1044942872669356068) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 122604942032908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486246157188947978) (lf 76969035464716) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16980484325) (lf 882806686598234160) (lf 16980484325) (lf 16980484325)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 1004410480452206634) (lf 57728186064937) (lf 57728186064937)) (node (lf 12617996332616565440534) (lf 990873288056373268) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 8117459212916736180292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321394720907) (lf 131952670539816) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852236851) (lf 1098987173548294214) (lf 7852236851) (lf 7852236851)) (node (lf 1008927827197329564) (lf 828755793682972708) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345131196)) (node (node (lf 116558232961156) (lf 136354475212896) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 9002776794681489833992) (lf 4094124061) (lf 4094124061)) (node (lf 16577781959) (lf 1062977062656868388) (lf 16577781959) (lf 16577781959)) (lf 3473689)) (node (node (lf 121508719730829) (lf 105013292875796) (lf 121508719730829) (lf 121508719730829)) (node (lf 8781650092016033906830) (lf 828739301008605196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 891820483057057840) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3440975))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 129755190755376) (lf 11745452171) (lf 11745452171)) (node (lf 15034138836) (lf 8117396136133673811988) (lf 15034138836) (lf 15034138836)) (node (lf 136905641238713) (lf 9003074066341757288518) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 117659421818926) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950965997588) (lf 1062972122370768988) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12987084341976450695200) (lf 120952453464100) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056439)) (node (node (lf 10330428900450144256008) (lf 136355548954736) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 6778691653) (lf 7231970428395444469768) (lf 6778691653) (lf 6778691653)) (node (lf 1117024664621465828) (lf 1098993765584617510) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941)) (node (node (lf 1564833) (lf 1004411578487455764) (lf 1564833) (lf 1564833)) (node (lf 12470512453668838203410) (lf 7748479264659274694668) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986896979) (lf 1062964968028782640) (lf 7986896979) (lf 7986896979)) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 113260167282716) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349415) (lf 882810542673657912) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855771) (lf 9002893894868871446548) (lf 138003407855771) (lf 138003407855771)) (lf 16846315707)) (node (node (lf 9731940489) (lf 1523770) (lf 9731940489) (lf 9731940489)) (node (lf 466985) (lf 666607514862911496) (lf 466985) (lf 466985)) (node (lf 1925349) (lf 909828284765110308) (lf 1925349) (lf 1925349)) (lf 8657969249)) (node (node (lf 12550627475) (lf 860290892048072712) (lf 12550627475) (lf 12550627475)) (node (lf 126458200178887) (lf 9003074032256896827400) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040943787) (lf 9002902914162754109482) (lf 16040943787) (lf 16040943787)) (lf 3391797)) (node (node (lf 270353) (lf 105015306240036) (lf 270353) (lf 270353)) (node (lf 1744981) (lf 882786895388770324) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 9002902918560800620594) (lf 8389566549) (lf 8389566549)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 134153237332004) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470319253) (lf 7453250299084138692628) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 8707854095871248138296) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476885643) (lf 102265856147496) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 1004418178778546244) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492372788973043740) (lf 93461307244580) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067049149)) (node (node (lf 1220629) (lf 138552290541646) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 909801896485879816) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 1044943972181000228) (lf 16443613413) (lf 16443613413)) (lf 3195149)) (node (node (lf 103914386186381) (lf 1004406080392364044) (lf 103914386186381) (lf 103914386186381)) (node (lf 128656686538890) (lf 882782497342259212) (lf 128656686538890) (lf 128656686538890)) (node (lf 7584210991) (lf 990893079265738800) (lf 7584210991) (lf 7584210991)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 12349415560) (lf 1044957720505810986) (lf 12349415560) (lf 12349415560)) (node (lf 16577650899) (lf 6789203541226405904404) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259417144) (lf 8117513256112264724548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940485) (lf 9298113868637915480104) (lf 9731940485) (lf 9731940485)) (node (lf 4094107685) (lf 1044946177043005514) (lf 4094107685) (lf 4094107685)) (node (lf 1826911) (lf 945849385739436068) (lf 1826911) (lf 1826911)) (lf 9445872510601273245884)) (node (node (lf 188435) (lf 138555109113976) (lf 188435) (lf 188435)) (node (lf 12685107357) (lf 882780298319101960) (lf 12685107357) (lf 12685107357)) (node (lf 8121032807) (lf 101158828245030) (lf 8121032807) (lf 8121032807)) (lf 3375389)) (node (node (lf 8117414157133615939724) (lf 105013292957716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16175079569) (lf 945832893065068556) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323209264) (lf 1044942872669356080) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 860290894866645042) (lf 15771984011) (lf 15771984011)) (node (lf 16644833492) (lf 7231970434992514236436) (lf 16644833492) (lf 16644833492)) (node (lf 17249018041) (lf 9003074068540780544074) (lf 17249018041) (lf 17249018041))) (node (node (lf 13892968591) (lf 138550143057966) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1099005867393450088) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821469) (lf 828760191729549348) (lf 17248821469) (lf 17248821469)) (lf 2023663)) (node (node (lf 1261038684136980488) (lf 9298239993616737894484) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 14228693124) (lf 9002857859474782650376) (lf 14228693124) (lf 14228693124)) (node (lf 1117024664621449384) (lf 828755793683021866) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3211559)) (node (node (lf 1564827) (lf 990896931314827284) (lf 1564827) (lf 1564827)) (node (lf 118211795902611) (lf 7748542315054057996300) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 1098999263142838320) (lf 16443662547) (lf 16443662547)) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 131951865233436) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 104465350082702) (lf 909832140437930040) (lf 104465350082702) (lf 104465350082702)) (node (lf 9224371956933029675162) (lf 8707754996888236507156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9298289549712696230074)) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 12416630952) (lf 7231790284410349322248) (lf 12416630952) (lf 12416630952)) (node (lf 1990891) (lf 1062950674377408548) (lf 1990891) (lf 1990891)) (lf 17249018097)) (node (node (lf 14698373275) (lf 1004413776705437704) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442438) (lf 6789068428839538032652) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1941613) (lf 8707773023381373927466) (lf 1941613) (lf 1941613)) (lf 3424567)) (node (node (lf 15100813469) (lf 122607894986788) (lf 15100813469) (lf 15100813469)) (node (lf 64327135158341) (lf 990873288056274964) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 9003001997752602951730) (lf 139104664576213) (lf 139104664576213)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 122608700391462) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443416773) (lf 9002776801278559600660) (lf 16443416773) (lf 16443416773)) (node (lf 16577880279) (lf 8560172059089269456956) (lf 16577880279) (lf 16577880279))) (node (node (lf 1155085) (lf 116559507521576) (lf 1155085) (lf 1155085)) (node (lf 133053390676114) (lf 1062957277017636932) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053766869) (lf 108856349081636) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653533)) (node (node (lf 172037) (lf 123159664394326) (lf 172037) (lf 172037)) (node (lf 138001260109979) (lf 1098953083654012936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 1044946171204288548) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 103914654638229) (lf 1004423672578670604) (lf 103914654638229) (lf 103914654638229)) (node (lf 12322920488879339945998) (lf 1044912086343516172) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 882808885621522480) (lf 16175194343) (lf 16175194343)) (lf 3539273))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 127555698237576) (lf 105015708942384) (lf 127555698237576) (lf 127555698237576)) (node (lf 16577650839) (lf 7748434233061047418900) (lf 16577650839) (lf 16577650839)) (node (lf 136905775554745) (lf 8707854102468317904964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171471) (lf 100067235512366) (lf 1171471) (lf 1171471)) (node (lf 7852204069) (lf 1099000918181838922) (lf 7852204069) (lf 7852204069)) (node (lf 778319) (lf 1098971775351734308) (lf 778319) (lf 778319)) (lf 1007711)) (node (node (lf 5838921751) (lf 131955623329876) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198940) (lf 1044909887320358920) (lf 138551150198940) (lf 138551150198940)) (node (lf 108807751488355205487820840) (lf 990893079265738790) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490077)) (node (node (lf 270351) (lf 1004400583371014164) (lf 270351) (lf 270351)) (node (lf 131956429406352) (lf 1098955282677366796) (lf 131956429406352) (lf 131956429406352)) (node (lf 141303419347177) (lf 1044943972181000240) (lf 141303419347177) (lf 141303419347177)) (lf 3342675))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 891817741525762098) (lf 15906201741) (lf 15906201741)) (node (lf 67626072694859) (lf 8117414150532183326740) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 9003074072938827055186) (lf 8389615707) (lf 8389615707))) (node (node (lf 26939175854089) (lf 117659958689846) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 630578717843881992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 909824986230177828) (lf 843877) (lf 843877)) (lf 1958079)) (node (node (lf 3959660571) (lf 860268901815189512) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 9002902895471056437256) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 9002812842170206535722) (lf 7449960523) (lf 7449960523)) (lf 3162411)) (node (node (lf 1826967) (lf 1062954525352886292) (lf 1826967) (lf 1826967)) (node (lf 133605361377491) (lf 8707908114877520871436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 6936804531906789441586) (lf 16846315731) (lf 16846315731)) (lf 3490145))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (node (lf 26941189333009) (lf 1062954527768805432) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555817045) (lf 8560199058696801173524) (lf 53332555817045) (lf 53332555817045)) (lf 68727329366077)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (node (lf 136351858475176) (lf 8117233999950018412552) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 945859281344233508) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 33537050976269) (lf 1062972116733624328) (lf 33537050976269) (lf 33537050976269)) (node (lf 7046995977) (lf 7453151215494289850380) (lf 7046995977) (lf 7046995977)) (node (lf 1639378441600868458) (lf 9003074050948594499626) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3391803)) (node (node (lf 30239724216359) (lf 122608700391460) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995510293) (lf 801722100888158228) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 7305757431078695960632) (lf 139104664461525) (lf 139104664461525)) (lf 3342701)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 134155384815654) (lf 31338833158153) (lf 31338833158153)) (node (lf 134704470204565) (lf 882786895388868628) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 9003002003250161090620) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206973497100812292) (lf 138549740404776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825623061) (lf 1004418178912763974) (lf 3825623061) (lf 3825623061)) (node (lf 123709890928797) (lf 129749620146212) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527037)) (node (node (lf 117108525670533) (lf 123159932829786) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 1044909887320277000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040927463) (lf 1044950569250865188) (lf 16040927463) (lf 16040927463)) (lf 3522833)) (node (node (lf 121508719763613) (lf 1098983321835044876) (lf 121508719763613) (lf 121508719763613)) (node (lf 13893197967) (lf 1098955282677284876) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 990895278289027120) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 882786900221427845) (lf 117657408552976) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1342130966965370923) (lf 111063492804656) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16711868629) (lf 6936804515414115024916) (lf 16711868629) (lf 16711868629)) (node (lf 141303956283625) (lf 9003074065242245660740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956875) (lf 102266258800686) (lf 9731956875) (lf 9731956875)) (node (lf 7852236821) (lf 1099000918718709842) (lf 7852236821) (lf 7852236821)) (node (lf 1827023) (lf 107756703318052) (lf 1827023) (lf 1827023)) (lf 2105591)) (node (node (lf 14429642887) (lf 123159932829786) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 7748461248061741924360) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 1098986069003108390) (lf 136905372803301) (lf 136905372803301)) (lf 3490079)) (node (node (lf 86441664369572614215221262) (lf 1004406080929234964) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 63228026183699) (lf 7305739392490930634764) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837160) (lf 1044946171204288560) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473751))) (node (node (node (lf 73733) (lf 95667980976156) (lf 73733) (lf 73733)) (node (lf 15839084684) (lf 1044957721042681906) (lf 15839084684) (lf 15839084684)) (node (lf 121510733439131) (lf 7305793440084505690132) (lf 121510733439131) (lf 121510733439131)) (lf 16980599019)) (node (node (lf 79724190736521) (lf 138550679928886) (lf 79724190736521) (lf 79724190736521)) (node (lf 466999) (lf 9002641686692668473352) (lf 466999) (lf 466999)) (node (lf 942183) (lf 1098976173398310948) (lf 942183) (lf 942183)) (lf 8658067569)) (node (node (lf 10537361555) (lf 122604673597448) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854511622) (lf 8560280116893024223240) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846266603) (lf 7453367404769078444074) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 1318945) (lf 12818104356) (lf 1318945) (lf 1318945)) (node (lf 981902380739747986) (lf 81367081975828) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 9002839868166017318962) (lf 2007157) (lf 2007157)) (lf 3195235))) (node (node (node (lf 5033385995) (lf 7896134290838605381660) (lf 5033385995) (lf 5033385995)) (node (lf 1369121227842846736) (lf 990896933999181884) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 51133398294557) (lf 8560235087493820203028) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658288700)) (node (node (lf 12013707411) (lf 1785946) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 74769341120520) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 1098981670956531748) (lf 7315693637) (lf 7315693637)) (lf 3227907)) (node (node (lf 85835946946058649289785356) (lf 1099000913752653832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 8707529812508821061644) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1044932977064558640) (lf 16175177963) (lf 16175177963)) (lf 3350935)) (node (node (lf 10847144907794660253702) (lf 115461539381284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14832804051) (lf 990873288056291348) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004498644) (lf 7453367412465659838520) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d92388c80d0e211d8e40d87628e7f206439f46f790321bda3d7c8190f5d1aee41686ba8fc320ac35d47df904e1aea271c7e309c51f763f084e28e831f7c271473f8fba138a39ec7e709c51cee3f284e2837f1cfc0df47318e8206fa396c73d037d1c2639d81be82bb1cb40ae400d8e120032382c70500191c06380800c8dff1bfc00646fb8df6003237bc6f7001913260f284b109921f44410873102ae060c40f86590cfe1f3c4148775055a0c02182c33906090bf619c82fc86030ce4180430386720c0a22cc4b308b1109625a8424885312d42144427896a109a215c4b508550e6625b8398898f12c426344c38962130a262c4b109893db625d8f6c824b12ec0924f3f867e3cfa78dc1eb1e353c9e2ad8f269e17176c7854ef186723bc277ac4bb1de904ae1a1812a9efb00ec1a84e838a1a3a0a73ac49b1ce93a4e01e8e9284e30d0c13843a7897e0e9a235c4bb08d50b561a082d485b30d0416c42db86820b6a191c33f06450c7619f831c86370cfc18d443b897a10ea169c34105a50b5e1a082d688e712ec239446f897611ba236c4bb08d911c625d84709d830d047604f7b80761e7a743c03d1d0d3de60a58f778fa61c9640987249eeb04040944f7389da17ea3e0c7d90f811dbe409876e9ee3166c2df4d3f82c606a25fdcbfb1a7d3dbe20a807486ab14441aa4f6d82da04927b5c0cb018e006a7abcf051ead34ee6138d9f02ee2ec25fec66109361aa25fdcbfb17fa0fec69d4bfb87e60fbc5fd4f698686030c0954f6782ae060a717c3f31c5d3d960b68f63817e07727b0c1e50fb6060c39cc7810e713d7e0ad865b077a1162265c4b109953d7601b83529eb7165c2ca84f09eb31f4c408c81310213d5e25881e5090a131a7aac2eb05ca22227a9c0b103613d466438e3907e2394a7a7c6bf0d8e1a927a4c5db1e913d360b080ab0351351e37585850d4d34fe6028d4707e234fa7a5cdb3185a0fc46e44f4982160f8246ec56d09e10c7e19f831e8ebf1dfc3af42e3913a0b8c46e4f4782020f8a035c01700d53d1625e84b908910f7625d84bd07b93d0e13d88cc9e8304041f04f3f8cc60c7a776c6eb1dd93cf6291836a9e77138c100870b0fcd0c8619f83209e730cfc33183209e6f058c0d74f358dba178433f4275868609d2799c07b04793cc61388f2f8b46167c278424380f6090a796c6df0cfd3cae19f85cd0ba20c8a794c02b1e493c9e04082429e4b13fc1a4475789fe155403d802b04861d5c1a447898f9a1e22791c6a11e43104c2fe4b5396b62d841f78b529e3f13ac276866e9e3b046c0c14f1b89621b9c2644f1989fa19dc2bc4f178f661d0a78acf010dd21b62789c4bf097a0dba788c63b0c9a1b62787c081048120de13c88369c7f3c3c28285011c7d3c3e68484fd1a153c3627885eb0b113c2e08583e4859b0cec1664f0981120e32783c4bd1cf6006c0af81dc8ec320a43b04181896213240c08f058fa23c0e41087309e03197c32e84f09dff15942d34efd81120e3a77dc569071619942784ef98cc2126c3554ef781120e4277ac66507a211ba3ebc7d90fad3bce01c8e9500353bc632d815b06013bbe19f866b1ddb165436c4eeb89760cfc33686d89dd300f41a84ee78be61aa2772c5db02160a520d9c5cb09e218442ff41b1836207040d94ee385c62352770c08f09d609440b3801a9dbf039c05a4edd8cc61b6276dc6eb0d493b660fa8ed78aee3b563f987469da71eec41487209da3088c0fa4ecf8cea15e2766c21d03e93b2e272836a9d93154c2ba4ec78aaa15d2762c74d0fe13b0e2bc8ebf8f0a1fce40687f28eaf3afc3ab4ec18c3e050416b47998f323afe40c87829d7b16a41da4ebb8f3220643a14eb980220d4275bc0e700d93ad6281802f07f60d22759c5b70b621b62758c5d90cda0a5a757c1e5037e131c39d88290f9d3ab63cc88190e193aae319863f0db13aa60bc80a49d4f04d4304814f1d4b18bc751c7290fb22052750c41b00e93a7e0e281c304ea1b3c16c412b8b3609d2092c66108dd01d60958013024901ce03a800f00e53a762a3857b8c72192c36c45778af613642bb4e9b9d2a048274cc5530af13a5e2b68093071d3a5607e80fb03b909ce1a182728d5f12fc2d283a68d5b1ab435e86ae8eab000c748470b8e161d523c7c7cd0f1d1e3640c87988df31be43c647eb8a3607fa3d9c8190ead1c0e38187b28dfb1bf43f54e9388320d3a748c55307093a3e3cd880d0f613a36383875c9d1715e4744c79910321fc23a7c81b0e9d3a1e289841e8f3f14341a8441f883e0d4a137c34304dd1c1e383879e9d0b1d3c40d87589d0710641a94b8f971e14345cb474d90321d323adc80d0eb53a060808405025139fe3ea871d8ffe1c7273ec1ed015a06aa73dc13b027e006a73cc13d0272006a73bc4bb018a030400d83d308de11b42b4838e9ceb19840b2846e9ce71dd4414881c9ce303fc14a460380ce01a400d45fd8c0613a42fe4e6f85d20b7c46e4e6d81fe39ae2e882949cd3070c0e581ae9ccf05840b283909cc7399c7318e6919fe0a746f14e679cce0acc14d82af19bd399673282b3055e3332734c2a1056e3342731ce631ccf399c15382bd199d399e67882a31bbd399665d82bd1b29398e6708dd7055637f2730c0390251397e72f8e61003e008c5b44e619cbe2b840148ad29cbf0084013802d15a9) (ReplayFast.packedGroup 6 0x42ae2e88292a15301ec0514a1d899a12b250ac019024d284e3888746934f269c509829d142a0aac8528a1ca14f142c2ff50a58682428e32482f29cc3068c73050a18d460cda84fc62305e54276291836ca137172407c83c4a133103c84bc101024d425628984171eb9269e19f834105263cc42e889a705822872849c67102e60cda848c03706a1423e2e78f46a11b1b141a086d305de194a845c3390cb21f7a7d9cfb303e90f66276836b07b210ea844c6ef0a8a16fa7eec5d91fb9421e26683b2a10b144c7be50838b1e09ec2d74fe1817a3f82840c6bf0d9e16fa83fc16f0cda11ba3b9c6e10ee541f60f480611fdd41ee05f80c1003541e60ab8659060141de30e82da8e131b8423c84c682eb078c3e787d50e121c740ba80daa0eb07ac2654429826a18242144dd18ede1de26dbcdb706e636ba5b1cdd116c6086c69348af890e22ba839c21f199141c6838907319da086c6c850738452088c65d507196562d0c10e8b06a0df041400d506d880610ea39ac7e70e693bce0438ef2a0c70b94831506b828210ea834c6570d01419e0f4814ea0cb1824315506382664162084c15f03510416084810503b941861e5844ca0bf00dc038505d874e0ec2470c13511c1416e008801500e141663728fbb83d23eea82bc33f02c607727fac0611fe9409e09b9026a0ab065c74a50539e62398a828c1631e7d413e2e885fea09b12840f78f369fe7056423f8f1c8a9b1534272854e9e0f058c7834fb1819609d206ec1eb1f620372776c1e3022601847f9815081af12c409a8eed099503560ab833903c6035c0bf80d501b21cb63968725028d035e399872f0e4a1c2406b8146a07340e40b48290a097143c2fd504980860802823c3b520571694815504584aa3d941da504383a60b6a820c061029d40e67729039052540fe08981e1030540f60a583010eee1c8a80fd01f030540ee1558b38a07317642375037806a01b281ac13905a540ce3d487d4a0630a2477844b5826e12d2798c0ff05211dce2638f310cfd12d625a83390c1a0a2435dc2cd0ee61aea817c3e508411a063708680a05b3dac13a502b819e09d2814c1bb01b9409e30682cca04b005c09050238bce046c6434fc19f821e9a810c16903b9407e39b877aa03b1c94396501b8086146c76744c9890e132280cc3390eea1c24180812d050e0b5a3a0c6fd0e814056138826f0d9e405280bcfdb070d40560e982d89ecb033c7b250138e2e1e2a0aac7050eb904460888154a023015c2958236a01f1b34355500d80760d52805ce95024d3f7e19f8fdea01300d4773801aa00f00dc1a7500580a610d4293836ca007059424a81aea00303fc0934fff89ce13bc2ff4ffb84963fea7fec7bd0fa53fee145801a9ff3057c0b086029e0f091479c40ad815a3c1a7e5c1571f953fde0af816100353f2e1958fca9feb04cc0a74ff39f6e03727f8c15f023a06b27f7c4cb1eee05427f6c6bf0d8e1aaa7f5c5791fd31c5c3fb4fe78dda198c3554fe5820210140934fe38c2e1b627f0c593072d3f7e333831f1fbb175436c4fcf82c63f3a7edc7070e753f6601580a29faf013c0364fd58cd60c827d0c2451f42073479c4fd38f260dea7e8c6e1098d3f3e1228fa11f9b1b241904fcb8cb20c0a7e4c51306a53f1e2958f709f8b1e543ea4fc385b2074c0954fc18f7a10aa7dfc06101b93ef60f580611f77132c7bb814e9f7300ec1a74fb78e4a1c6a7dac157030b061478187d109893ece3a5878a9f6339fc2654faf9cf20b627d6c0bd07313eae336847282ab05540c14fa98b0613c27d3c0af0152006a7d2c47308e20f2c2564f8b8b1a3e2a7d1c0c31f43091413948258f861cba39cc73910493e7e0ad865b06053e76128825e9f3708ec12f4f998a220d327cbc135029d3e167c281489f2b05942384f939daa15e27c8c16f0cda11c27c7c1e5098d3e3606182729eff030c7bf4f8b81760e5a7c4c50b0a953e1e33084709f0b3c0c3914f8386b20dea037cee700dd3e061de84588faf1f5c4004eaf9d5e03727bfc59b04e53d962d282729ebf10f41b64f558a1a0d32340c4c70d023cc63f287d09e1f39fc06e4f0d842e332239ec75f0e793bb638487ce9dcf012c02681dc9d9f1c1439d4ecd837e1f82757c71f10053aa605d80dc9d3f32fc2818ccc9cef1b8424384c6906f0fbc60f482d95c20fcc58b482b8b3609c23bec77d0fb520a608585db052d209e00780170251208605f8e76903f143c786481b89623aba40cc3431e6106060f281809027009c754480d89fa3b3a403c4bb1ec91ffe2598f5e8ffb197c77642e39eaa0b8a3fcc27d106d1f662ad8f0e8f9b071c74f47ab8dd23b9a3c0c4fb1d990bfe19c82fe84d70cf41354397896e0e5a398c7810e611df63c0877c8ee71e043b9472b8f021caa38fc7810e3d06fe3ec81be8e6f1f6439b477f8fb21eaa394c7d90e5100363bf800c8e971dfc3a547178efe1c5a382c7cd0e091f2e3e687ca8e2b1f3438a47b58f9a1ed23f3c7ff0ff91ea63ff87a88f2b1ffc3ca476990261da23dec8130f791e4e40987928fcb208440f47c590421f123dcc8210f711dde41087768ecf20843b347df90521f7a384c8290e111f0e41487c28f7720a43dd47a390521e8a3bac8290ee91dae414876a8fc71fe440347c98ff21f220aec80d02b91f1e40687c68f3720343cd4765901a)) (q (ReplayFast.packedGroup 6 0xf141e3842308a20db41c88375170b0bec6798d0d060e325c655851b1e4d1c2e164875f0e162e145c4c2fb193e2e0c64a8307191d2e0e2aa8242937b170c5c189bc970b146c8244b8385820afc14a829717322e34164830717062e1428d82170086155479d49bd855a0b045c4404589d213cc00e8013008a2e6c56f89bd05522ee24decb9b0df7088c14a82c9173e146c0218201137a07d2022c0f509d2007400980451a562d9c11182a91be60aec14a82971c460b241838d4d1aee146c021807b04021d3c37d404589d213cc00e8013008a2c5c5ecc2a905762cec5a7829716460bec183820b1e2e2c9a02dc07d0dee016c04f404589d2139c27984e5003a003c02280f506ea34441b5839b072a346c03e8553070a1e8400680431941011607a801d0022003c11181f50e861e343d782a905762f640038043008a35041b5836d072a108c1e283c309c211441c883851a852f663d7874d003a004c008800f0dee01ec03e8bd9052a0a5c164837518020db421183c50786137c22882010722350a600cd67060e386a5ecc011001e37a41c884510786108c1b683751bcd055627484f3003a004c5be80f502aa2e3e6948bd916ca007400982a9057637c471082971a960c1c10480431aea43540fa4155803a004c0aa82c11a4d0556274815505822e3a0aac0f505822c4c15682bf19b633ec14b82fb060e327465980430aaa01ec0aa824296fb32246458bf115f22df415582bd1872316414b82fb060e300460982091e2f15540fa8f17048544de30f906aa26b139c272839b06d644ce00a838e9d1701f42a98e8b07094136199904c95b300a40118ad88637092c0b5831aa24f07fc14187650ea1270610281f4937b1d3c3a249b3901e18ba4c0c8090502260452982a9138126064de8809050226cc4c582a91301296600c82509497192479149b3949644cc4d983f707f629648938a60a267292c1549133139e0aac89389daa2670fd44ed90a5053a26e2525d133149626cc1608a60a267292c15582a913b5292e2838031149626cc1a4878b0e9644ca4f3c0f913cd44ce2838031134e0d040fa829d0406082c4dc82f10c8e274a525c2a90a0e00c44d3834106921e2c3a581f5056a080c1058a4b05e2191c52e5127867e069c350833693cf17241e349bd90120a044f38a4f055226f275ac69d1463143c30049e790120a044f349ff850227c61518a5293cf0a8c15d89b2917f15542bc48b98c9217f2404c281101222e44f889ed13ce0a9c4ff48b98502279c4c289a7067e0d0c12989e113ca099c45f89a704a627844f2826706820d0c14488b8941f268c1fd8a0e93ff4294507480993ce26144d382cb06820d0c14d89f104a627844f28267116d0a061408a31130a42ec4ff89f5067e0d041a182911e620a4c00c89a309da170427784e90ba2094450789e1224e3ad419b81a704b22024501867514153ad650789ff13ea268c338880987e2096450585551d6a269c3fa88090e7615cc2f4851b0b52188c2a38a069d6b1e2475a5127941e268c15f89f0a2331d340ff4a31850228c428189f494630a0419f83412156283a140c2870502141c28290ee850328c48969127050244cc893912d14620a04160898085030a0488c82c1225e2b3288cd1350582194488c5135a1ee0b0488c513180664342895c013003202d288cc33f06820ad489849ab86923afc2ba4281867e0d044e98293223226e432889af09de44ac4d584e909da00c44d3820503ea1d1c3b285470b520a0288cc33f068242ac16e911913b544ce897899ea26342ac53c510f8a12443a897c33f068242aa896c33f06823cc2140c267050144ae19f834321d528c619f83411e62449c518898122560ddc4ab512b867e0d0414880171d6f00cc75b51298066039c7eb4a31a24e00c44d3851b21760cfc1a0834305820a4414980ef0032170427785d104a2267c5188abd07e244a43c08a48a2531d0c3d7873f078e15542ad845115a2434c55a5127850e0cfc1a08f3121de0b044e0512587360ed2406c5551019448e2298386a2430dc451e511f9daa15d288ec0a309023a62858d0b103e9254e4a98025003e26424a9c96b0056254a88dc27b0ae9446615b82c11371445e19f8343222144563228546a22701ec03e8a2521c22a2a888c26304b6158c128510f8b72151a886c40307c13c9e2ad873d1e4d2b1656883f51589442e88584fb09f227d2885ca930a0e281a884c4eb0b11441e3d487bea20b1bf429b51038a1e17e42778588a20304d483290ff9d46052a87ec27b118943ee2b08efca1f30d0417750f786820bca87ac4ef0bf5435603d90d4a1e701ec04d50f1801e005c09350ef867e0d0454c90ab14a543b6128825ca1d7021c12850e980f6027a873c0e721cb13341dc50e3853a299a870c33f0686437e2b6809304a143760078350a1b7156c1c250d984f6230a86bc01306a52a86275838e9327264c4e2817915413af61ca80d31d7943563828748a1a7158477b50d180da433e00a80b4a19b01f43a487150145432e1cd8e96a19310b4863c04f06d94316040855b070d430e03e80a2a183144c1a650bf899a111a85ec5cf0bf142ee19f83410216176c14c50b98ac2162285bc50d212142d6266844e9d0700f474150b38fe615ca858ca13013d277e49582e511b5269e4d389dea15f13d4856c5ab0ae9) (ReplayFast.packedGroup 6 0x1cee00e80370a5e00f457e807d0e7525f603e87430e921ecc38a80a302e605e45b086a304aa2c9c2ad824305f60cda4bcc1f516720814591445780fa00dc01e8afd162e14bc022801d0576115c39dc0a302f2171e2088b608aeb148c591804916ad153e2a4854f09da147c14b830b1e21115e2a9850100fa25e44be870d0e2e1c543c687f70e922e7c1c385750af20d2c0fa845308ae16a436f858d1e5a2d941018549103a145c3ef85c70e75202e14b82fb060e2e0c59348058a0a2a9c31185e9101620143a587f303ea15dc10185a90a912a9e2a58547040616a476c49bd86da2bc24c1c55b04aa2b92416c55b00f60e1c3d0875f0e2e1d2c120809f04ee07d2297c04506990e262298932869713ec0fa820b164505562b0838e80b715b41c84045807600dc01e801d00260044007834509e613a4289851106961434022805b07e60e240aa8b67105a2f6456f4155801e0044009801d00b60fcc1c481550a5d1bee19a82628a5f0fcc27983ed17361394274852f0b921bec5dc452f97aa088c0fa874306ea2f341b684230f5e03d41e4845105522ee429782bb179114be2668c0082ab003c0088013003a016c1f683f3071205546958d2509e614bc68d913506ea3442297c5530a5e1c3438b878d0fee2e7c2ba83950b521c1e26683b08a5f01f41ad80a301a605cc84384cd095a0e543388e8a82ab003c0088013003a016c1f9838909ce13cc0aa852f1c9e0e3c1ba839b1c8d14be03e822301ea00740fa87430e921bdc38a811500b2026a0aac00f0022004c00e805b07e60e2411184f303ea1d0c3a487470f1a1ebc38a87650fe605521c1c553173e0e0c1ad415587e60fb427384f309ca1c1c1ba84e7071e0e444c184bb09e644d41cf839d154e36e472185ab099a11840aa83b901da07b42238b75084614ba4c1c0d9226a36e2383c7071c96373c06c835a8e0f0dd438380d301b2421c6e08395173d1c1e266835b1b8239041b5836d0742108c21985ab06b62ad46e08ab7050609942978173013601ec6b8857384a20cbc131452f895a129c338898309c215ca1c4c0f509d213cc5c7435b80fa027a02dc4e909e6016c5be4155889e2dd437786d880b70d6c27484e709e6139402d83890e0e2e2427384f309ca05545f591350a5d055611181f50e8e1d143f986fd137a0fac63a84cd06ea31a41b5836d074610d40aa85ab1845260e228866107921b640058982938b12940b284ac82ab31d41dd89c502aa15cc3388b85894a12b40b28472938b31d44e2857302ab13740aa8536938b27244e586710cee12942568c5308c6067c0ee49bd87220e3c11181f50e860dd422887af07d6170c4de83c908460db485f8c6a937b088c0fa837509761d2438a83eb00160e6c63589c508c20e7426689bd13061b645bac44f0c26111a4c1c09b02e612b439ec6e9089d1c1e63c838f06ea0e6c6374389871232345f9873d0ab630543838bf3191a0af414b830718b51cf676887430f1a170c03e873f0a3231bc1b5839507091c1e1558c3a87130e245fa83eb17de1c1c3d0878d0e2e1fc42a9807d0af2028c338817314391c1e5cf839506d614be1ba8be88713154c03e822303ea1d0c3a487470f1a1c543f98b9f013e0e0e75e857480b713a427984e516fe2da45c0838307d61d0c3a38b7b0fe6016c1ba8b7480b70dac1b68423086a016c1cd8b7682ab188c227405b872a1ebc3c685c30aa6016c228838900160f2202dc9830746133425284a70ce215cc2d483b903da0aac82b829716d9011627384f309ca00740098011001e0554022835b00b62dfc5b48b810b860e0c3a1878d0f5e14bc5bb85530e7e14645ba836b06da0e5421183c500160e12297c39108a20f041ba842306da2dd21c1c22309e607d202dc4e909ce13cc272805b191a2fcc1c1837518dd0e0e11185c306d60db41ca8423055630ec0fa83830e8631e43d7873d07210e0e03e822303ea1d0c3c6838308a2114c64284cd18020af462d405b89ce13cc272805b17ea170c1ba8be906d60db489a839508462fac2a98b9f0f3a1c1c3f187030e760f04297845108a617a449c8bef0ce21104252405b970a016c5c4cc7b071e0e6c296c37518e1016e11181f50e8e1fcc3a487150e861e3403e855300b614b41df8386970b088c0fa87470fe61d0c2e18b850a5a0dd45c4452d8aa61cfc29685749713170c11181f50e921c543a187af18d20db421183c500162e22600c4a5094e0ccc14b4b89813e03646114b858b86088c0fa87490f961d0c3d7839108a20f04211836d06ea111c26084cd18d619d424549bd81b2308239ec45107810d6e57d8ae115fa2b4c2e1835a8e170a5c17d830717062b921adc4e909e60aac15e8ae915da0a5c17d830715c62b9428d85550e7a2e0a022c4e909ce13cc272801d0026004400780f5008a170c38582c1162a2b5415f8b0906b61edc3af82ad160a0a5c17d830717062c021adc3c5078e108c228836d07222c34587851900fa154c1ad8ece8e1713a427989bd0e160b042e180f5170a0ab42728b890f621e6c272837519aa0dac89a839519ae2e7e03e8e9097130f14211836d06ea33525c2c2ad19b91c2e160870b0b8603d427484e709e6139415f8297042e0dd45c4875d0f6a0f141e3842308a20db41c88b848e17139427982c10b8603d427484e7057e0a5414b870b0f6e))) (q (q (ReplayFast.packedGroup 6 0x29d40a289751506075c36884bb097e013c55282d906b20b7c4724a83897612fc553835d129a104c5618403157612f425d84531279297e4a6841706b925ee1c98ab092f3039c1d9435d86ba2a540edc6d50d8612e425f83b303b60ec2380c7030e01101e208844687bb12f425d840707be0f7400b84ed1e25253625c84bd088d0d76567835d07ce2ba21aec35d006228221aecacf06ba0b0450446739eb218ba1aec94d13aa2b3c339835d0bc225e4561845312f62ac24bccacf1ede069454182bd1411253656786730b860d7428183490f0e1f8c2f4894d13aa19c456184b909761054252494d88a619d45658ab08ce72b3c25e84bb0ce50d7656784bd09760d74339cabb1e16297c5c78ae486bb2b3c28183490f0e1f8c3c187af0b860f041e380f513aa0d74561894d0ce617a4311870a929b1b0c36882dd0ca61c2e20a8f448ce72b0c4ea84b9097619cc20a894c8ce704d40f486e1091b3de4263435d959e140c1a487870b861e0c3d783c1078e03d44ea80ef026a1f242468057006a25e4090817306b912364ba850306921e0c3d785c3078e03d407783c1026a1e1c3e489790e1619cc4ea84bd097e2f64246817306e60484552800f06d12f660f48bcd82961c943e984ca8e171f8c28184b9097a1c2c2f44b8f880a1ec2574c3fb07de2ba44ea4b898aa6114c1c04b7d880212ec25e83df07ba13a486b4b598c923d125a7c4bd097e115a593c5111ef92c162098b0496471444584c41106992c1625c84bb09490e4e25d84bf012615b41c94b018d4212a2575c5d1052d2b2e2ba8aca95d31ec455d4ae5855a2752571c453154f3c2455849bd897a12ec78549ab80623ecc1a4498385b60bca4bec4b9097a11324bdc4bb097e3c241c585751336154456584ff1d863ca24bcc2b71411076e2df81db0392144484889579efa03b24aac3350d551f5e3eb85ae9017404c1ad4805813e1c4437f47c786d20d9c00784e506a11ede13381fe8f6312f425d87b08f6b173c1ee47b182020f7a3aec6a3034a12a23adc4b9097a1c2e311844c8bab10542a74575897612fc2acc5610715153e25c84bb0d46129222bc04f06d10ede2a9834b89fe26aa121cf590c5507e63758edc808f134c07583b6808b0414886400d806e00f40098011077614bc1f3834b0b8607e40228ae112be257407a84db057e0ae45848b070822090c148829715fe0034587838f07360e7489b8fdd0c9e1344226400d806e00f45708411162205e407a85c307ce007403e84530aea1edc3d8800d0f8e011c1aec48f091a19cc7dd424396220eec183907f16020e4458784530ab60f1c74785c0808b0d2c1608044847b01240ff4045802200f401b81f9008a0d2c28285c30a5e0f9c00e823d03ea1d0c3d783c708a20e44579845306b901161a58037007a007407a80450e86090a11ecae7040a2b8a022c011007a00dc0fc80f501f22ba4004834b0a5e004c3d9874d0f1a1ebc15e8aed047a2bec38584ed008a0e4457985530a9d01162e183e7008a00dc01e801d0026003c1dd84510782108c1b68af108222bdc83f8675052220141648af915c614641058200847b03d401e8037069607e415b82bd15da1e3400880f915d2256c4ab80f70012002c00983bb047a1a8c34c8af70ab22bcc1c8907f052e115c7ee45599306170222bc39d071d08f601e80370e9a1ecc4aa895912b6255c57485050b86011400e80130b12095411e85a915ca2b9c2ea85d91d662be43c0821d0e8a1bf43ad873f0a6e1564313845715c51d6e28d8ae28d7716e42c44591a0fe11bc0b28336847b095414b8ae515ce0bec11e826715c5115e0ff82010b22182c35d41f9869614bc01b803d003a154422b81f901ea2b8457982430e861e342a7c5c106bb104457b42438a0a2b8c0fa820515cd07e6297834b08ae13bc2a885c307ce00dc01e801d0026003c2a78ae115e6141403e835d0e86136c15e829715da0bec1838ae515c6090c0fa8f270eba07e4382435d89d615443d7873f0dee0f14211835d1379153e297834b058200dc22b85510b862c3c2ba87b10f36153c2e0c07d224515d61f38037078e114c2a74457801e004c00e803d006e01141f384568a9f1044588445788ae136e26d82ab055a2b8226dcae905822c1222bc56d0ac213bc27585c3052e0bec19f845715c22c5458080f500f62e0c3ae87b50e0a2bfc1e2804908460db458644578ada15a42b2856109d615441608505056e256c57d8ae515d62e0c3d9875b15c61d0c3ee81f50a36080c4be8af8869700dc00e8b1706962d9c28084570e8625e222bc037007a2bf407a8b170a5e0f9c1a58b6705762d3c22b8b59002600443d987af05522cec26d839108a20f1c2e0880a89b713bc2b68297164e0bec5c1434b806e115c5ac8b17007a2bf407a852f07ce004c0088561072211441a587b30f5e0f1c4f384e10b822cec15d8b4f04aa2c9c12182fb052d0d2e2978011006e115c5ac85610722114458b803d15fa03d44bd897f07ce011400e80130e860aa415d82b516762d3c5a28eb104aa0d2c4bc8b2716ca136426d807b078e1edc3af800d048615d417d84f105221754759854f05da151a4becf110a951cee27083c68b8f16e42c484eb0abe1574788910e88af00dc58b803d15fa0aec5a7845716ce01f4297801d12fa25e426c873b0e1a1e341c384530b8d) (ReplayFast.packedGroup 6 0x1532634c2e9125530ee49685e1125503e603e80f8987300540364c35838207340764c1383da06a2600c39d1df92e3e027836a96fb1334254482183da03b239fc1cd1041011639f804496033cbc13a4ae983d23fba06bc1e901ad19e627e867895cb11e48344ae383ce3fd256cc4892045132619484c8943f147c50f49a9820e26a2567c02903e907e619f81f8959700ac1a44ac389fe3a6255dc32f1f9d2ade09e82d892e3187c4b8440d80461032558c03115b12aae1959078954f0cc47834aa583de400a54fc1e51ced103e207908e953b12ec73a4a9580f6155412041299d2a04a2547c035024d2a3628f85210db129d624c8a749513182c1664a83898e40cc1cc4a758796297e0b2846e94ab00dc0364a338d9e1b242ee8f5a945f014c1b44a278396070c0d543d9802e04ec1ec4a1f8aba14242784a19845a01ca50bc52506d5282602881dc8457015c8388225045641ca4f3c127035527661fa83fb1905272e4e582ab055231c24e5cc350582379a4dbc9b71be20b0461c49b785560aa464549b1934e08241028962935307440e789799fba0a5a4bbc4bf018a07724b8c40320d525be089811910d125b614482c492d316742784961817616341cc49518d821b24352494f897640824a6c1e50305252e3729064927b0b0415689e8926317442fd48e5897212fc4bc473b856227ca2e0c4530e76170243fc369001e0d4a3f0c033010e3b7a3e0c64912f91ec60d184a68f3312f425f8366888b1924222445588aa0a741578a5088ab29941518a4c87130fa41c44445897212f420d844483b70d7422a81db13851e060d1875d897212ec20a84a68eb7069403a473f88061ed2380c17d0145102620487b48cf319d42f446278bca253a312c267224d115622a8371138d15d638b90e8801300242ba86d50d8612e425f85bf0761171625c84bb0eb9155e07f8120839300a43c040098012072420a894c8a9f069425344af8f1a2e7a206c4fb1da1102e27d81f4877f069425c84bb083a2c021bfc40b0f6107260e481db13860dc41ae41c9939600241ae89c703920dfc4e183bf13b214441eec4bd097e43741b443bf93522d3c4ad8043042e007c1ee89cd00fa1d6c27a8553077e1d0c0fa89a4877f1bdc1df873e86ff12bc4e341c9938e07240e8809706fe06a420689c3095f0d7422ac377169e256a206c07d06ba1d6c25c84bb07ba273420884a50a9e1a844ec89dd09ea154c2e1901686ff0d744e38b4f12b60dfc1bb89c286ff12e425d8411094d00261ae840d001227444e5867913ba27444e18097039207440d5837f08aa27744e889c307ea12ec1dd84211265115625e84bb139a3c2c212c9b7055626921bfc75b07ea13dc01583490f0e1f8c3c587170f0601f44a884bd095e12ec2298455139a3c2c4db85c50e021894313873f0aae0dfc3f087c10f320dc42124799897212f425f894b08f621fa3adc51b13511c062e285e90902028a33cc4bd097612fc5be89cd08a613844e3893d06b224c2270c4bd097e1f1a004c00908322532004c8e5081a0d745c7870109f200ac00484e115562adc1f485c306921e0c39f851b143113861ae84f90cf20ddc270467980560fa42e08799069113861ae8b8f09c10026472840d0e020d745c7800906ee13864b88b4f06e22a7a004c8e5081a1c041ae800909c20ddc4b744e1881a0024472870106ba2d3c1b88a9c81df40740a4400991ca1034380802b06ba13e41f483490f061ebc3a684e109ba025c0e481d10ab6114c4ea83c7001203bc33c8a3314c628441bb897f006a048450f81af0416080418382c9052119e6270840d11ca1c041f4802b06ba13e41a487830f5e114c1e380ef0ab6154c3c387e30f161c5c4b6875b0bd219e41bb896912c209544bb496d80fa00d4090817301451c065468a9b171e2a3c1f585c306ba13dc03e86c30da225f4329870115120dd428c896d142e01244d88a55141203e24d8ca17006a01f404b81c903a203fc0908173035e26c414889e7141300a44fb49e785920bb403980d313ee0274105870d0e9a08024d8c2fb060e3c9c5134701971e2a3c03e8097097a07240e884bf06ce0da4276800f0082005c027896d003e03e452a829702420cbc0d740f993aa03e438049ad971e2ae2472c40d129a0d7456488e508322a4427b83e706921e2c38b8aad00fa12e425f83b301a6027a472c02b08322a42416c03d06a910364a6835d07ce106c4e889cb11ca2764416840d138613e401583490f161d2c4d88781134920b64e88097039207440d584bb139a114c4d284fb105a26fc0be8876905b00a412a89ad105a26c24eac45313cd239603e83e706ba13d42a989d5139a10344e1802b06921e0c3c587850f1a1c5c3f988e5070d27562a9835d0b821e343f8855309ea42b44d8499b8ba225ee07f829691cb01f488e435d929a0d745528a8314be2a54504850711ca266c015894d07ce27544bd834893ab2534209835c92f723945538ac313aa297c54a899b00561e2c38b8a75014628bc03e897a954f253420d835c954b106c4ea4a8391ca266c4a6835d02f2104c5614a7591ca266c52f8a95005605e48544975a152404c79248e5929a0d7425d84bf0806104c55d8ac312ea2b8c472497586ba253420d89d5097212f4226864914ea051475b897491cb0d744a6841b13aa12e425e844d0c92)) (q (ReplayFast.packedGroup 6 0x41c68d083b0a0db113c22691a10d9e097c131919b018a0e8407681c303da41b4752843b20e2254420083cf007e468c8d2c24b066d468e02a801aa34316d411947e58d9e1f947ad45738ae6097a8cfc1e110d94676227844d0d9e1f94836843b080214547ad519ba32e08ca782c1e51e0946662849168a32f1b5c36486d50d822a348b4919589ce169a8c9c77505f941be36b86d50d9e0154837843a87ab1b2436785dd07aa006a8c8c565071d463e06283b0810b021404181dca31b01441b550d78c120d6486b842aa3170a2481351898a3e08da8c3c5651df941c6838844ca0db41b4226518588260ffc51947398cae12040ac8738903711ec0ac881aa307120447f51818896133489b85cf12a143fe0f090fea2ff14c48bec11302a317840a847e58fca10ea8bdc5ef089d19ce8a586090ce5459e0f3806122cd45e63678ab71d82050450b915f08751236370848ca2ef1a7c300516786b204d47d687a70e4a1e4c3de814906f20fc4213503386b240cc265515d890a04540f38061098a459c3e881b922b940ce8198fac9d7b1b2436085b31d79453e1eb85dc9e6b13b427785a68e73060c39c8f349da704cc305914e88533b4c21450ff822643fa8b8c6c90d9e0a34808d17105b53d660f4914b1eb240428bac11320f940463729010a2e71b740f284c69e3b055c1938f1c891b07a408c8483091945c60e58322a2df17bc352516d807204828b5cf590c59131e19684870bc218ac263501f86d644da555caab0656055c80f51698a3e151a4b4c5a112d145460f39150a2cf121408a84c51eef3ddc0a451658282459489b49b3936644728b2c5db05b5386e09981e905be386a8b1c2ed19e545861768236a2bf176c2785011a0c6404405044598cb6056c22c4d0f9a1e0dcc68349b38c121eec4d947e5879a113a318c1190bca0542316c6310d6618b2261c6e50bc2130c315c7d30fa220443f2862b0d6a3cd27bcc11903d204cc7bc515d9e062532306c0bd026e1832742c65905fd1efe3058e85014118361ac860d0f7d456e1ff8472879711341e5844ea2b308741028b1ea2af1b847dd5155971e08ca801c401087532761ab900287970f2c89b42298452083c10d8c9ca2a704d40a442438bee090a24dc49b1f294546030913ca29f43fc315514d8b320eca8a0c1132281452e37284caa2930eec21d51478032005c0684f799ef213125e6c0d92289060608982e90dca06045e6514582260cb454f84870fa61f443928f03029206e44a6514388e60ffc2565141865a3c127b0c4db13960dd41cb4cdb83d2132c3e88f0302262f3457481b916cb03640bf49b79ec2131a446c1351119136e4db8b6519b634a21cbc4db072d3f062f0867d8dba1c8c39487e5102a19f435a862a991f16b4647863099b70ab41608cda9c831ca440a80a08f7f3f041cc47a982ce390418f41b786b2447489e87bf036e1ea41cc513f83da25da89ec135223a3b4c0a7513b82a2319c89cc37118e131be0f48c6ea2470bcc11849e7803205844f3511d826a44320c0c1b903014466238846b02d20f82886c3590c1210aa5f8c6e709952d964db8bf09397272c5b250dd899a1aa286bc1bb073134061bb83751a0143562988c6ea16700c41a450ad9d2a050a847c6d70daa1b3c16d831303b9422e30582e50c5d31be3738c6f0995421e80e814aa0f3041c0ee50738dce3eea3cbc79702994186830844ea0e3101421d47978e561e5a835c16f02ce0f8a57dcb6705822bea834c14f1d4618aa3adc4150eb5408e88c8742a043005c03650178dca036a73fd0b30e8d036e0f584cb1cfe036a11ec51d0479400e3bf83989feb041c7934f139e2603b27f7c4410a99284e0148a1321d13f4e01480031427284c0fa4ecf8ca23b3a411c4cd08e1136e26d8afd05522cea341cebb070d18a62f086df0e661cdc40888231e6a1a0c35a86289f9f00b40fa41518c622054394814d82a206d40a64fc5888601d2782c487153e3c140c346298b5618a2264c6e109913ece1b580cb04dd3cee211844c9d4b113c22683ff0875352e0b38602844f089c1068c9c844b08941068afe9a2310441a74cd5855a2f725b2cd1117d20ab466a4b57809a10ea58bc97108991f7e0b783228dff2bfc1088b128c4f182c7528ae2872f136c58b42438d921b046a541bf8bc2090c265415d8bc24192078c5e10c4d01fe5ab8b6506e22d5202cc5e10dba02ec25b81e70c56205440787290efe06fc84587df0296053c1cb80f100fe195c089811700b2057437f4f2d80a610d41b64f2786120a5a3b7c1e90c1604cc37284cb0fa61c943b788111512052c156862a9e2f31944ec8c8a858f04642f282c69e2707c41d84f078dba17843154ecd8c1604cc7664edf809a0b6a76ec6e51db307a42654ed182663eea742d08b101d07fe74281fe9d9f192428a4ebd899a1a92748c4111f713a3e2d283b49873004461c4e779fa61e9a73ac401226d393e26689c49c8f3f142654d0d8dca3432720c10303b9386e0898bcc9aeb0d642154d6783a603b26a5c49d0d49350673c82f29a3704141f24d0d8ce6132a679c14105b1335e1ce8e9699671c541ad4cab8826113a650c7110ea10296324844e8143182c3174003814a000c0504c97809e3cf2405c02b10163ca264acf590995323e40887fa990b030c1374c6f8faa1f9c2d64c6b8ca2) (q (ReplayFast.packedGroup 6 0x248a314c92b0c5220ea06dce6f01b5277e496827b119d248e898822e8c53248c555827b0c51248e172883f13bd231e019806c916f147c2a085950b3245e206dc0a1124624ac04b80db01e2028449589231eb220e241fc27b116d03c62da91972332147c2a380f109d220fc0f780ab01661b3c1798e791306231c12e83a51235231e2ce90eb1ff60334847483f81e2465c8cc851f0a8e13a48d891af045a02ac05986cf05e6113c2268e79107e260c00d91ab023a042c12e81a7084120fe0668e7b030f0d8c02a40f18a5608b48cc91b10a3e151c2748c8f030e028449582dd0d921b0436782f300c203c412186a7089644ac1988141052e260a078c1e7107e30ec463843d12de01d40788afc98773a9c36e892c907f09ec371885f22fa233a314c92d1876236a0c3c2dd012e028436486c10d9e24ac41f843d05e6050416d81870d4e44ac1988296830f2114417883d12de21240f08489065a18a40c34c8f812e028463482dd1256248c06dc6e500c23ef40dd80da98d3028441d4aab9556232a61dcae30dba3902555c6e30c4e22da41fc0a112560b7441f8609026a2114371882f21fe18ba53ac8c7107d248e4918842918f231c13d89189247248c492492b908e3d0c495492384f62322489c00f219d242e89582968f531b24360916e836f06bc20a81a8814302841d7906d01d602842d980e3036e242c3d491c50dae1b540ee830d1ec51ea613180a901ca037c3d4490b81ce16cc12f486d85122aaa3f3c37113951c9e36e8928836f02842da912282a30dc462040a181421574836815103e206dc05883ab232a3fe42c484a10b5b0cd40d741b782a207c483689130fce0b742d683ab128e1c9c79a80570b16038c0db891a8e4f41b403380690142054448987e705ba16b41d58f3503e21c9c4a3855d0b4e015c2c5825b235641dc0dbc141121606dc48c47e78756470a2d6d06d0142054448983ab1e6a24140f8856f00ae162c43680e3123605043f385ac92371b5c36a86cf05b607741638f268b5b015c09685ac90db02842ae906d02a2244c1d581f10e4e169c79a89050ade01a403380570b16096c8d59077025a05042d687e783c2474a2d6c5ad029d1c9e03480a901be39e443645ad8dc61c9c3f385310b59244e0509199224505460a8890290db1b5c36a86cf05b646fc0ee415182a202848cc823082a30284836806900ce0b7443681ed01620bcc489891b066a096c49181cb02720544734492383da1b3c16d8ffb1ec5246e371856f0b16246c49485310bc2323a48dc56f0b1631a2489c2dd10da02c40f6906d014215bc02b86c9124e1b9c8398913025a2ba419a810f04b6304c0b18f6292271b9c0f481ed00ae41cc09a8ae9021e0464489892f12363fe453a81a912460c94572486d814241b402b858b18761b8c2b78c6910da14c408985ad029a1cac4014c6983d2435261dc9272376471a396c50f0b110b1e36b86d5020641e2050c90320de02820a8c1a90946049a050d06d01421cb41d59197232a0b1c4aa890500ae1b8c79a85fb23860bcc167853109b6043c0a88906858f41b48e082c70e59255636486c109422552396c3b120da028461d812d00ae1cb482c8900987707b436b8ff912ed1cb605080c503da470483680570dae1b5449386e71f7604b44bb9057239902868e48c6901410b1e1d581f100d2097c131917f1ec5028605091c107563cd48ca91c9187641b40348067142e1cb44a3919700ae034c10186cf050a21bc485876303c2044c89e8745029a2464391843b0ece10f474085ff122217941638b810392322a61dc325239e46d2396c947075646540f88057025a074c8db90910e5923c612580948e5b465479a8c3b239e0cc447888cb10de242c19c815703c2044c25b872c987717ec437892d1876044c36e913aa39302841d591d1239202848e083ab1e6a46548e7833103e2475412f8f638dae1b548d991cb1ec547568368069014207c40e991b7075624140338a17232e162c8e182f302824752396c0bd0e59475629891d518da23e41ac88fca3ab015c08991d390ce06dc4354d4b82d6352a8e8c2dd2385473e36486c10d4e1aac24e85fea39341b48e080a1075601a4131833722ff1b3c12f824b060e470c17984cb9cf20b6a050c90301420ba426540a1a0da132c8e0917f23920cc402b86d70daa038c07580a103ba473612f91cb811e46ca050c6e3025a4164436853103c23a9c0a789170e52050440a80a111b1472636486c10d4e32ae65586aaa2ff41b426591c100ae038c07586e30dae1b5412f8263066e0c340ee812d20b224a48bf886c8997249c8dd81e9125641b449380570d9e1b9c8e382dd1cde132c3e98725029204b416c51c78dce2ba28e2c1410899470e8cb82309c8f391c1bd51c181ce41b28dfc1070c051ea630186d70d921b5412e87a9236546f623d88fea0db41b42d99199046546ee0898870a3573fec8d591b287b70f6c2ee51b985d245ca8dbc6d70daa3a6a8dac92d065a21ba8d9c56704a146c62859168a35f14348b451ad83da02c407651ab80320a5a8d4c52506cd359e0e18d66a34f03048d0c13d00a946562729194a3370a946ef4dd79bfa30fc1568dd6a0e31084225506da34241b41d5919aa0df0ba4482506da0da03a48d39071018a02a4057844d235210c483751a9a26e0bcc11751a78742) (ReplayFast.packedGroup 6 0x1fee37188468b5f163437185310b5e1fec40087bd0efe435a8b7c4ed0a8d45962918546a2c713b48c64b21964236b46e783fb184d45661fb8daa968736445a18cbaa2ab36b41bb8b34a24328ec8908a44a29736b46e183f1184d44f601e834ea27717cc891c4a30d5943fe36486bd0b7d21c63718870a1fb14fc29c8f00a1b714ec2a08f00a19f148c2a450af84363e6a836c553215d419628f9114925b05e40be8c1c91d314442c448b590ce23a4195890e911f215444f832b111d22ce37386e11259217645988b50902217242dc48510b523264648898a0a3372c6da83711b5938062838e00929b15bc4a647278dca1c9a783c1e71e0d400e2d891989fd718548b14fb58c3e45927d6c5931f590f6630b83d89f371404567449b8cc2126a679c61f19e530062b28c009eef0ccc82845c78a12171a5abc04f16ad1f5e3eb8bf09a6734cc1038cc89e97251c4504f438742285a492c5b112492d0e1058d2e85d72d0c17589049e1b07a47bb4ef98026005c0384ed38a3e14342a44d49806e344264ac0e704c52d8e0278a1696bf10fc8634b378a2242423f2cc950fca3d2a590cb21185a0fd460f4b2187f20fdc6d9490d818603b237fcb5f0dfe088c1048d48919b24347f088cc845308a459b4b1f96c62c7c58a820b16412c7e1118b1e9d3f14941d085a69c8b364471dcd8706ee2caa705c3f50691369e1bb83731c8932be04090da995332dc65483ef195d31161fa83e916b92d7e58e8b1104162d7a42dc47710b51bfe6918217193508a611491590dfd31062818d2896870ba44544b1f993e085c6934b19988231341f78c4495ff087c58c422b84562c7c5898aff042a2c1a58fcb430442081c58f4b439b4e2d0a700c4ff09f2349a6dbc4fb0a02141c71d4da784162c6a6c4ce9f0a0a141c6d94c6998d20fec1f88e0a98d3381c1f98e0095eb31a45778af507de2bf2634cc6907f60fc45ae4c6996aa0fcc5a84b379b122cdc6348b029b1336247868c909b13088c1048d32992b32547a54cdb9846309c60f8389184932561f983fb1b5531a6111820b163106160f28184924b147c28485489193249413c88c8966331a459b8b3106e22cba634cdb706ea0ddc6d349478a6a14cc4a34aab8bb62aaa631c50714252f362828a12953f155403d8feb013d253627f8e3e9297361c6c4837316551f5e37387d6926707947da492f88f624ca493c44f20061132484c1e9233d23ce36b86d5116f04141ef487197e214c43eb48478a6216ba41bcc7d07de318a411c15908f625323f2c83718491ee612380a904bd0f3e22783cf08991df61228163065e0c8239cca9f0efa3f2a394c3d109591c8e19a8ef8837f1b940df46b18dca32544a544c78aca0e741c543fd8dae1b542b382512396022c0ee4243951206e418040db892e1a92050cc6901423d0c86790ff0b32241448386dd03ce162c47c80bb05d21784030915111fa10f447d81190c6244f476987210e4623543d187b907320d5c1b8913707760ff2050c8651e86131c2c28c6901b6241405082430d6217fc75e46b19e86161408982e903ce16642cb86c90d8244f439187291e06205435883250e721a942ef862d0a56448c8aa91808e7311d4249818302b223fa358c5850d921b0426686aa81433d0c26385851046028206dc0db05d221947a184c70b0a31a406d882301421ac419285990b16044c39c88ef11a6242425b9151227a035448b8721025a1e8c1cc83570fc91ce63728cda8d633d0c26385970b2a1b2442340db98d2036c2638f430b0a1664367892710e21ce435882dd1cde2adc50b844d116e05048ce46b1822623cc030907d064e055c0a686b10e421dd47cd83028e733d0c06d84c70b2e165436483310e7121ce2c2826281433d0c06d80a10a82097c8d98c3904651ce639c8847908e351a411cf43098e16141988822908f45ec27847398b06098a263c865120a0ba4263856f120a241c6348113065a3f0489e44c79e86241448384c710460c942cc80db066e1b2412f830d1d2e1ce2411c0db04c51ce60f081130e72208c47f405985d2182409a8058907f20a489b44c7898e2402417c0490401131e2c580a11e861664417883f0dca211c263885f10ce02e483a82e90bc21dbc3e987cf10c220443d190650c5a0e64435852b06ae05042d9919c898f0284417883f05d20284417883f03d2211c37284c6908f1b94174917510e520fe0f48871125e2f348a0482f908620fc417884922e6211a41cc49d0d5118a631488389ec70c9c194887281b73d0c2d9906d219e07bc06d80a121fa063c7b186d70daa44ea89ec0610299435686a8906a2773b9c11950fd81423d0c83690cf0b2a036c0f790fd21d6097287ec6d70daa058c87e82329f2b12547ca50ff8b0a255287ecee7118d435619488e6a19f02848a68f4291a702ec05c88d2a11f044c0a647a9a306241a121c49d04861ea47ad506d81b6028489882329ec7231c1194f598876112a7a1c90321b231a2793d0fd12213c1e0f0882e901f203c783486d83c2044c4364ea78aba1622720c1eb229522f646783291179323e2c384f098770b1c00d4b4581fe45b2339c6e50ce503c6895916c81b7028407886cf01b62adc463822e9557042c1f1492389261a9246dcb4506e6381a41fc2e9108d18a641f88da81b716d4078852b0142466406d862912aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae6131808704b93a1e34e872c9ba3030c13a452f8a5e0d3a697cd83055230b245dc8bb1a1532ce124881898d30ca414490311ba2409a620c56908c20e42595c05b1eca0e3258cc4ed09d2151a57fc45100b52b2e89a839b06a2003c0088aa106d52b261cd836a958f14345844ab985560af41608c30955b2ab415482bb1bc52ab662e82a3187920fe41f8ec09547139c2778600953300440198f9c952f099c54a4a9382ee218e7b1886295233a1c0fb470180fa1c0235dc5090d752a2e1fa8aca950f06948504a7d897a3f8a533c4ed09d2152a52dc3e700ea2c82529c4e90b11290e0a0861f05b50f4e0b483d308d928ee1f48a249457400c13a4a258a0e2b2a4aec9a712ba083c4f24a1b855a3332121c329048528161038209165527fe57f8d2e93eb31a458c49f1955644da4e8c2f905b126f62b08390932f0b7c46a49918a7a150c278496ba15a0772460c893118609e448148bb962637941548c669107141c27d8e02910313e4620474f89d6139c2a3423f868204e483c81ff8c2a0b5a0fecff7035107ee7ad85be83ef28ec4d388810e9e25ac107804303fe0a0452981fd152e07dc5128555132e27d4280802303ea1d0c3d9874d047e0a240fd488183fe0a045298a3b03ee265c0fe8a97067e1b5c362834106862a4c2df85ab11820a2445d474f937a28ec0fb8997067e0d0c440822d0e9e220a440c9f503fe0a048718a528e9f07dc0ff828114a628ec4cb834106860a2444041ff83ee07f404b825e83ef27d451d81ff13221d3c06c896b137a07dc1a1833f21be2a2c0fe8a970aa6269c7cd87590e8616ac3a6878d152608f45cf8a87072a325a3a7c74f137b28ec4d3820513e907de4d38341137a07dc46a49bd86860cfc86f8a8b03fa2a5c0ff89910aa628ec3a7827b0eb227d24a9c02702ee028a3acc501223e3e6a3a7c1ff13220d0c19f90df151607f454b89f51f3600a426bccb30e9107fe4fa825303fe29f2141c019002204820fec9f503fa0cfc1a18283144a158c128801913e20cfc1a08290850727d4192823b04b607fe04b89fe83fb28ec4d38a7d04aa28944cb81fd12d6010c10782591322254c26c89f483fb28ec53e828304aa265c51289a704b226444fa89bd222600a41028a8b03fe1f6402487590f662a1c3a787430a4607d426b8505221e07f454c90ef0c8e0b2c5334283947629f412a8997144a269c549851b042209644c889f5222600a40e481ff0e861d1c02487b30e9a1d9454387d91e6607f454589d10506161413f80d322490a0e51d8255132e0a0c1cd8c3902a9274619f834109d20a4c1448a528507034c14185a9217126f687089f50052444c4d38a3b03fe01244d68a8683ff28944d38997040a07fa4d6c39b192d265e4d38267144925ce3228f8892773a5454748e5862e26a2306c5930c191ed64968b6b02f62ea236ac8751276121c49a407b80f61bda20fc2df0c510e4e50284b9097e0e4c1d843dd897a12fc8e8439387260f74548803b0daa0f745488f7b07250f761ee8a5b12e50f7647283938726290c1028a1a8727265c1c9897307ba2a4420f909505822b2220fd0b700110f764cb80290a0e07d43a48789159612e41f383dd15921ed455c83f1239e00221eec3fb07de26b44e8439387262ab481184bb097e0e2c1c684e71d710e4e1c98ac90a0a265c1ee821b14850f7603e8ff3005207d452d874315221bdc4de89d11d0600221c9c9970052290c10d80d907ba2a8c1ba835d0a160e4c556807d14b62a4404f8ff30e1a1bdc4de89d1007a107a1c9c4bb097e0e4c5158a130a02156456351d584ce13621eec3dd2047296c54843dd8a260f727f9c0431435296e25e84bf06ee0dcc1ae91d1154526f607a80f314b626f455c46d58daa1b0c8c185be986f170c1e3480f901e30f41f78c36901f0fec1f88dea89b301ec0ffc80f09b2135c0ff8240901f07d4170874309ba1ecc12042e1a04607d2121c2e10512182c32c880f0ed61dd4121482582ca07bc24a81ac8fff3ddc0b18f37035a00e480045f588fe3fcc41287fe829704640f4814a8bdb17d42f684f0a3a707b405881aea3a3148c1b351bb82da46ea8e7c645089d47362e685cf14bd47260b791c78cda0c7a8e1c523218d470628585f8a37705a400d462785ca189a7d5c523087519a60b78faa8ccb199433484f0812302441c851b58a42185c2784fd7806e3f5a8d5c03b011202d25a2c1a116893ff60d18f6e9f53021c00d482d883220b2687c553070d270628389c088572fc47fe842a9a030d0430a86d899a715fc7d4405b8126016a619c53f0a7213c2589ccd305820aac6194b0d964e3a4c0d54b0b961634046874b0b96262c2c1b88b0c99a72f9c1568cd2a35313ac273854aa33f3f74149519d818e04aa8ccc5d70ba61b62681c3eb1a0546561f78d1ca30714441a84fcb8a4646340954e738dba19647e58e730cfd46062e685cb0db118be3fd86b90c5d45fe2848546a2fb184430784f0a2f7166c8bcc5852111323e2c08c8e9d5b0d6c7568b9ea083079c8204f278cc2335637486a4994b33546524d33812e26025a1c43900a60db2442c88511350886793883c842b2d0c6998221042a32428bac367235245ce29386d89c132a342a348db91b6382286bc3731b652216442827b106534e613a85a52351211e1f483f51ca9200610282191a71) (ReplayFast.packedGroup 6 0x75c36882d905360b7439d86cb07260dfc3508409097212ec79184130c8a12a40ed8173034e0ad414f8987140227a401385d10c0228c41498513141a0c1c4fb89e307e225d21bfc37f14220ae44d2437f856a0adc4ee429b85ba1b440eb82d90d960e4c36184b909760a6c20a83bf0ca63a0c1bf82b7055e153c542437f85364984365839306fe280450889e913ee0acc07f8f3107de27cc73082fb060e17144c389e30eae28321dfc6cb0e160e4a14dc2dd0d960e4c73683bf08aa27a414d89f28b831e343d785c08e771cec93189bb055e26fa931c2b50576299239dc9ef0e762692930c2a1053a284292fc26304be093419b525d8436447a528c035024127364e68a850546298a4e6c2ab057a294249ec4bb097a1094785893d1399496e25c84bd0ca2113261bcd0f001630da92cc4f9005e0d228dec6451e892f6632882f88d972f6436591bd0d8611d4355858524b12f6625d894517b146f65ec84bb157e2f6425d833512892f6625c8900957f46f4432447990a611e4426494591fe11e448348a3915611e44514941826a2f6243bc47b128a24fc240887888f711ec43e847910ed11ee23d8487128124f655f82c11401109649e842513b924f649e8a6305522842497d25b090a24ba92dc87708ee21d292cc4b9097e0ec292bc6110c1e1b3c6699088a4ab0f8c2e7865d0d51494e19f84b90dda198c8184ecb869e0d340078eca8cff179c244867ea4a31b847de524f9e5e40b2037c03300dd49361188072878b03d41f883c4a49710047aa52498a16191c4985247858230ba854c70d2151491652182f2a07719241184b29960640ec5944e89917e3a248625243985a30641558bdea2ef143c8bb52418a161802504c05314113e3e3738f8ea47f40240d5523d9fee06aa91dd0d3072215a43554cd199fe0ab46685239819a006a91bc0b3015639ea26bc0d90046135c857523581ea0f1a8d1c523234548ce29f88850cca05c2188c311066d48c6332831902e148be33086a690c3217c43088670c1a21aa916c5bf24571b3c3608652a45313c43fe85469d5f079c03087fb9d5e1fea913c335036145ce2b584f0a06314948b94329865240c2912ceab0ad617b2716c6750aed38ae76485771c5a19d47154a1b943632e2906c6490bf539de1ac8e7683a3073c0e84f1d83ca3c727d0c3311f412176192885c940b081450240db8cc2036a4e0c031138141962859064a03f0f3480f4ab982ce48324d8c031157125764d8895c9517140c54548818a0e2202860c41721813b3619d8ecc8c571b7431549b783ca26da8a2c1e5228906060f481808c630ba4318501f89da407a8a0c1e1228101162e78044842727fc6488cbb04262c0a911c0e70465488632a86aaa43f290c226521d84ce2fe22bac5750f41486e01590a8a433290c225521788860be290ac651045d378670f8cf9055637827a7cf4f05b5484e33086a8a4230cd47a9520f83de127c0d547bb86b21e8c3dd83990d7235d2906c28b0645482e31a86410db148262d985bb2301481e30885289a773e642df48858cce19ac61947b58f6a34ea3fcc7f911094816239846d0cc212b270bc1410c3e3a925a6c5090b112d1e5a68b4706ea385a5a6c37306e22d323f3c8bb0fce136a901c545046548060f681b6a3ff1bbc7b84f1d890a3c724ffca0513fd47f636486a8a3f7185416c51f58cc60cc46a3501d8dc647d2571c13305ca407457148238226208a3b7c2e50edd47e679985be988707b4058890c97bb2f7460482ab182d05460a88c42a3ef1b3c1d350338b2640ca8fac5310c4d3d9e1958f66a3e70ec41dc91f1818a0e9a8f7c3591f5947b633484aa83a3074436c51eb8c2a0b528f4c74d105d479e28389aaa3cb3ac4235481b8dc2206a26cc02909b1447e0118501223e07d255cc50703e920be28e882e842b089c10a4aad95722ab28f1cd25055237ba8f0cd2519b20a8467550ef8cb243ba8efcbd516c203646e751dd8396070c0d646af819e1aba8edcaeb1052041c0924ebd8dd23af42df51d789ca13b429c81fa9f4b3e9402791d690bb217415e8aac90bb21745fa82a717c1217615282bf19bd216e42d885c942f40ac50b827488cb1b642329108a3b31a5c34586d8a3af40ac50b8275018601ca8c8c39b02a909de46182771075444e1db89fc9f4b3e940395109a3320f8a69fc32f1a7d42e60d4816322213e964498fa521720be411348f182d623c2723c6e70a62391a73bce771f5943d629a8e469f4b42e42a683ad192d0c36197830d1f4a12aa877c48703ca1a0285cd0b91181438e52182ee9f13149c30990c6900315ac1878250844f20041138f8895b322844558ad910ad42e60278f43075a0ebc3778c970b7e115c21f858506ae230c47d8907120223e40f484830dc202f42c98a82962716645b148bb962622ea856c55d0abe1b62833c13305ca419a850c4e5221141e635e85dc9f1b15742b18f8ca04740ac8c8902284fb20ec13e8892a04f139c87a50239d2e09c2700c7f30aed36de2e783e29a1336dc7008d0909ea341a7f9c5eb0be213c27d4d02b1d2d23d619688f49967013c0198fa89197099c2aa87eb000e0902462c61505b520f64628277107921162778cb28ff31fe442288ca84fb09f4481484584ee21127f1c0c5017e0e3a7c4c801192608446764801843a2002799c59b0141)) (q (ReplayFast.packedGroup 6 0x1bbc8be841ca2b7215c39c88909cb7396c68283f91a15396e1fb83fb1a4938de71b8e5aa29f0fdc41b511b906e0fec7a851098abe2b9633384f0909329f430d84f0908321244208ae51085389e5ba8421085e1132712c37706ea389471483eb1c4d10de22584d3086e077287ac75d084131b67f9922a98cb19ac2784c5f8cca453a57cc75d15e304141f0469b8d361072577c98706d5187630e8c6515f20dcc636461d8c3a0ddc1b88af08c3b2bbc1ba8c5e8c33187430c84f0a19f125c23550b38cca42b68dd84709e1b15a420e4ddd887e21fa5a7cf0d1db129a65a78a688c870aa46ee46378c6e190c20e4e3787f60fe471b508b8b821e0a833cce319da0dc4672505791760e5c1bb84daa0ab158c27850318032050a812c1190299402e0828420a01310dc20e46cb8d96065c0c58d2e9fbf1a3434c841c9fbb0bcc7e3c63d0c9e107207cc04301f13d1686d86aa9e4733cc2264f1586d22e3c21a8ee103b93c4636286d70b7d259e0fb896706ee2a02709cd4b06412d268be8652968f2d1c5a48e129de714a47804eefa4564222773c6150ca53b5625584ad0cca456a759d205094d3aae37486a69d47134c2a74e9d839a07140d64e9b8d8e1af43294e95833a06440ee4e6183f23bac2524e198c460be250bc04f142d382636490650d5134be0a181dc969338641bb8b489a3737f41608c3e9a1f0a3c2784d01a2fa12f267fc6910ead334621a845698c30ae467f4bd78a8a08c2542c0ff0035286e5428a1a972f2f5c5cc84f5172d2f5e27d850117ad2aa6575829302722aa261bc2b5057233325d6c1cf038e06aa5b1c66508d52d662a9911a969f023c8df4b058206050a556d15f23d52aa68fd82d90a42151a54dc64705f12a363668470950b0b046974a7b8a023f4a536c5010a0a32321e1c78d0f5e343c00583c294d3040c0ee4a6580520d6a341c5530d05298e13c88ce949b31cc1608d1294631b4414a4a11802e005429c923288cf119c0e84a0d8cca11c2442c31904a11f7619f888508391e6e64a825f066e0c3c50044e389fa154c22985c30fba138c3cd8703186d282615d82bd1859280620e86a5067e0cda086c13902191cfe24c873e93f7181435f8fc71a1927de37785451ee105b600c816d1d6211ca4f9c6e503d6018c87a433b955a33445f240ef867604cc07749ef8a12433a4f4c41d00123d0a4f1c507216527762e183c4939b0c4c0ee49c7806a112241bc837138e32041fa8c60938f0fa41f58c66906f20dc64349c38dca422c7519066937f023c0ee49bb871e0e342b4846e934b2ecc5d5837706e22b5c5b18bac931f17e44c785cb0b9a16d44d0c5bd0839263e8b785f880130024504406f801201ba4c3c009206125fe004923e92fb00249144979801248224b5c0092449257e004920a92b700248cf493d801242b2232c00908c924ee0049108916f00248ec487f801225aa3fec009201515ee004857a8f83002449d423f801208fa3d8c009116d1e6600489788f0300247044085801202123aec00923311d5e00491808e7700248ba470b80123402094c00902511b660048a8c83f300240fc45c78012171a368c0091fb91b2e00490548d87002482b45d580123bca082c0090209174e00490088b8b00247ef454f80123b9a270c0090ff912fe0048f10897b002478a44bb80123aaa25cc0091d6512a60048eee88ab002474e444980123a6a212c0091d29107600486d883bb00240ee44078012466468d43dd8012062474d4393801228241b540058016001404f437f8052009c5f1436f8ba60b6a1aeced51d910a6e27684e90a91076e3a187490e8e1e3438a87f30705075e27685fe834f0bb4226400980121b2c1c9875b03ae069c3658393127a0a6c0ed897d0ca20d741b889f7082214ba0edc6cb072612e425e8407034e496c0ed835d06e20a6e1bf836f07ba2d3c1ae829b09c20ddc0ed437f8d960e4c25e84bf13f60f745a7835d12be0ddc4fb87990822139443f436f83ae271c1608aa88537075c4bf82c112b5076e0eb8a9b0582270a0ebc455001300243658393082600245ac81a68013075c5088a850576076c53189dd01fe069c3658393082a398438589a10ca200220ebc1a70d960e4c25c84bd053627cc16089bf03ae27cc16089bf0d960e4c0048ffd131d0a6e3658393057a0afc4d2829b00121e044c3429b857a0afc4d281a70d960e4c25c84bd03af194420a8448834f069c14d8a7b03ae299415e89ee83af0dfc0eb825f034e27bc0ed8a4d053629ec16089bb01fe1b2c1b7839286ff069c3658393053629ec4f782c10baa26ea0ebc1a7053629ec4f782c11376076c52683070da2075c16c8f3086df1054730429b834e076c52686cb0726075c25e86d1097e174414d835d05b239b414a80170e761a841bf84e50a260dbc534837114d90dfe2e886cb07260a96209860083b70dfc15282a3034e0a9c50889ef0d960e4c0ed864708263d120edc6cb072612e425d81db001210743d8898686ff069c1bf82ad084a29943e08a84884b0dfc21281a7055a29ec22ac6cb07261a84582442586fe043c14386cb084a0e4a204c11904410dfe14381a70d960e4c204837f137610965258424888b003c8124409881227344f94409937e069c2228a6485371b2c14d8392877f1054547437f8d960e4c0d2875c8537104c8de41a785ba) (ReplayFast.packedGroup 6 0x98a186c30d05c622ec4d0830d139f097c31c8f690dde16d44e78893040f269c103820d13c90c3645d90b7012a268412f88bb1ed20eb42de85b501d6038c74b8a7f112646a4533825f14b2416c4e7880104a214843109271065e0c347134a7f912618e44e78a59a4ee269a4e7c41d20b620024d0c5b9117526160b39208923b1bbc32948f5817e0942470d05b04a11896021851b0c4922f682d8ef900e211342a78b5720c205c245dc09524b522d64bc84130836489239fc5b5075a474421989a0812b0ebc04a89008e1f07b491e43d985220f64149414f9daa053c0e8466b9a963d42242c32f235a19bc39f8499023e39f21ebc6650bb9025617782f30a8a08cc04a858505de0bcc8bc86c90c924a2419a895123ea1514260806901c603ac68882c71d9e46141eb4463812e22ec78841b7849a343c18f409585e6025438782ee829f118c2554095812a098c179858305de02542a28649075a16cc0a7923f1f8e06dc2428fa3221219ac45a844500ea10fc1b49206916b096c18a885c890b3da4242486390c63d8c47a448585de06dc0f4814f075a15143358863116a22f4470843f1f3201d44b78485098a1f3c3d18fad06ae1872470c32d123906de2d9814f186a18f437780950982310c0f691ad036e4ae405f9110829f16cc1d6863d05de1bbc04a84c105ba015c0338069166e038c075825b1ed22614470843f00ea12b424289cf1e2a1a04047814e939f260453f89cf067e2a4a0a7c1e9087e121426287d30e4a0b740ee812d029d238602b88e0930b15fc7fc8c13035e06dc95c8a59077d2456125831f051e180a04ac09505e5237e8dd801b0956402a04ac2ef012a1c3e0739202812b0bbc93c80948d0301a43018e7b020a10ea04ac2f30dde02547bf82551ee1025604a90ee8cd70b741d6923f0ade16cc7e38655259a10fc33588fb0906241a335c66b11be3de448a466b83d21a0204ac2dd05de03ac07183ad00d2019c02b86ef012a4224788825f0c92238421f90071d9e07ec94f83d904960a4493183fc812b0b7417780eb01c60eb403480570dde188c2c18b370b66095447080950e1e0cdc19f866a8e1f019c10185a901a605cc7fc81dd03ee442c387876325aa0a146988a448e1f1c3c3a289b1160e261296ac6fd0ec614dc1428a44812b072c0ea84351cf602547ee52d3a1fa191c6a352d188ea11ec1e984849ea3023c1284e2f9ea2446c7178836890b13042424185830a2152967c31504b54b3646a88c311fa183447c5143a28612aa965cd6707fa097a964ce7b085a015243ec1051275121636a8483090a21f28abc80104bd238648e86e122ae3b4447052c7a1b61072655c6eb19554b1630b83cd03aa10ea961ccf3238543ce07580e303b92126424841c995732ac9444a1b821e286a877c23305dd2c6e19590ee858f0b1c1484b0793c200ac8794a05843232ec583820f192527fe585861d05762d1a10cc9ff140a086c10c8b1aa4ef28dc10289ec963b49dc58e820516214b06226844f080a44da935c30b0f3128ce1a084a3032649ac22343d78b6619243779007088e3b3c25381fb07ae28ca22ecb210fca117425240ad827e02b295fc3571f594af63ab90a6a57743f43229288a573398479b52b78d921aaa95ac44d0c3e249a958ca2f25614ace513811f25554ac683b8366812b481c77d8094a55f0a3417752ad835e06c401a8ff6951b46ec23648af839e2a3242cc8af10b14aae0e580951cf10c76190816714620c72954c3411cf2006c0ee810705b54a9e81881dc927f46ec048491d921e237c48e860d119d24d69538dca925f153c6974879925e24fc49a847f10f117e63ab85f8a54f2cd41ba8db4a54b00bc5b452a38c2e2b9230dc61b0a514a86238847307fe0f8294fcc3b00360414519529d997e36cc1558d7aa5370cfc0ee52999fe61a9a94bc039025138de1fb8e369c2f385c226528d9cf639e494652958a260d424e6c3410282273476052939b422cb41bb8d96a523113417c8cf2a51f0c24904528d8a421882945c1f712c60ddc52252898dd61a9a943cc1d05823692942ccbd056e3692941c5b904614a066ca8c1b055a35e24a4c5b90465250e4a19157129134c628b851b0a320dac698527f805e2f7a93ec65103fd20ce821812a80cb01840328832a4f7186416d52798a8a0bca87ac75721e949de10d820f19351ca639484aaa4eb3fd40ee5273884a180a4a6c5030a0e25346954c658a161a243c043238646199c63252718a161d5c2fd493389ce1152476c089074d22ee7bd8980872f272c45d8373072d21864308185126605644764ae5867e1074254c4a915c949be2268cf31cdd49b6222903699a304141f240ad814e02b2335cd4b0cd607740818a308cd70cfc6a581dd06461b1c335866709e2334429447df8cda1f7a935c14103b9389e4e38e26a4d31bac2df49798a1e25e430052678eae412a932c43f00e9498e2188a32a063005481852618eba0f82261c9070986241292dc215112548b6377922ca47f071c0ec80eca46700241b65229a41202140b8522583da06aa905c6c706160b6a34dc68f0d35482607480e103b9481630c841ca3b3044c42b4ccf99e2333c1568be2a38b11048dec00906d1467e25684ab07fe19a28ccc2291125312e8e281dc8c8733bc3218c4aa303134420e51758dd21c2a8b7c59b0686))) (q (q (ReplayFast.packedGroup 6 0x4e424284b99f4e359a242ca2f00e2417c01a86490fcd11ae2dc814f012a18540b6846b015e02a4328817088d70254235814f0dde16d438580e51ace416c12f82631ed22002235c14f012a05b493e445d8b6a16f40e84185920e121c43241719cf20b5a0b6c48502da053c37780950682185405880e1015202bc73c80e903ba041c7d384b90b7e30047b890ff01ce025c072845d020e054c4148171236611ac12e8475064a08a40c2889889731bbc2da8a11083912160b6814f0dde12142df85951ee2025487f84b9075a03941a0826303024b2c27081ed0022005400c8121066e2bbc5758cd5045234448ec861c890b02540a786150dde05b41a084848973053c377816d012a1854072834109723dc42df859520b6138612f818104a112e63778485a3ae16d429f841d0da22c1c278445d86120c4c12e435b87da453c719414f812a053c791418184be0c1c131416d812a0d042bf835b0dde05b405480af1cf2160c30c818086b705b404a80a9015e39e42c1857f0c3203944e841818b664824472841c82db0eb404a816d0b7215fc0c085830c3224742e886ef1eb61c2c072834106b617442c2830b1fea22d419b435b83f20c366b382d883f33be412d83150f3106060fc816d8b0602542bf86190682053c0b68c330bb212e20b6c181012a053c3778f690afe16141a085b30da21c2c2ac92cf105219bc0b69110830309540728095029e1bbc2c1857f0b0a0d0416480d30b52060461a85b304521b443858cd3061649ac28b8337105225ec009848506a245dc44b8bfb08ba2bd40219049224e1d341338743195210344d88d628303053c37780e5012a0d0477c85b324d61c2a0a7c2f901cb0eb404a830d05da039490f410b8bb641ac41440e5812a0c341ad80af01620bb407280e70152060473c8341089a053c29d854104ba042c89b8f3d002e4824918873e821710b408583cda34e3e9a0a7d22306b503962c180950afe18641ad8b2721f6161405480af01620c341768341089e487c2ab80e5046614ec2d885b719a6053c87a40e581ca037c03392a883030c3404a82ed089a290c04a835b04b20c34176844d0c3e039c0588097068208cc29d8541079a1bac27090db12fa21242e8895108ea2404482818110c90f361ad830d012a0bb4226814101620d04947833686b721cc0348067061a02541768f69089a290c1ad825b1ff6444400c83ad079a0a5a1adc095068221cc18682ed089a05041ad858510c243ca439c94906b515660aa855900323ac22f6c2ed243d0d6e04a830d05da0d041ad90810bda019c03480eb01c6097c954808f18951c9e4a187270feb3eec4804605805242c22f6c35b04650f36226901f089d0d6e04a830d05da0d0429d85410b6a097c2de921f05a21b448b9841c861b4a0c04a81f90a8a1bbc84491d71dde16542f68cf3088d07e67918095861a025411781f8861b039c0fc83cd0b0a1bac338830d012a16a40698e6f046214ac85b90db0b6a098c1ad841d066a1814480890910e50f360fc8095045e039c1e643cf9c72390c1b98b60879b07e41e68095045d0f360fc87f50a8214ec295830d00ae222c12f844d075a2e3c1e680eb01c60f3c21d86050da607747fc89091cde2404439cd0d12090f3e0968e6f1202250c3938872879b113422783cf079a180c12784f0911716e43fa48739cde3eea430cff91a960cda3fac1f9012a08c2186c1f9012a2f5a0fcc1f905c60c343fa86450b0a1bac87e86a510c214fc29c80b10c723dbc23185b50979218618687f50c7214fc29c88610b6a48fc25e4861861a07e43fa86450b0a43f44e792888feb161437580950b7e16542cb8c6c83f3025454980e703f2343a3eec33104a107e63ee830d0b0a19c404a85a901a642dc7b485b501d621cc8d4886103f20d6c54c905b117a094419a826086b729dc0fb898d005613fc2bb8a9f0fea288c38a90e106b629ba439c5850dd64aec53f825e90c346a42c285210a96142c12f91f511c11f7618685850dd602542df8f11210243fc2ca85970fba31b460080e9015e02a405885851956113c22683311cf621847a1842d002e433c91447dd861a1bac2c28f710b7e165c2ca90ff2102025463687dd1ace1614655833110c23d0c00a91b304bd2186226844f1d4a10ec2018eda8fbb025418686eb0b0a16fc2ca859718da42047888f7101d621cc1988335153222f2186c7dd061a0b8a0dbc1b7064111ee08381dc861b3da418688bb1ef602bc05480b1012e0eb43ee85b501d2038473e88610a721bbc31c853f15ca223c23d857b134e0a0452782cb1115218645d8e7d061a038407485b513420eb405780a901620c9431c853f0a72025c76a847b8d9a34dc36688990dde2b943328e2708f6218276ac899012e15ec4558463021e3c1442a4e7d9dc61f72713c43f1cf621f421d4d378a721bbc8e88f3d0726184c50881d08fbb343c073830d8fba0b8c1864d31920a1784483430d861a343e04a8a93940a224a3eec8bb061a16f42da86390fba2a4c6878f7f188608ec771889922b622aa687c8bb0b72098c45d830d0b6a48fc2de85b90c721f742bd8337235a304e05f915695273da445d853f061a0eb429c85b5247e15ec77d85b90cca16f431c87dd012a2a4c8d680bf1f3a2c1e2b5825e9527053c44992cd087e21e45a08d8f041e34da186c30d1342) (ReplayFast.packedGroup 6 0x112c17c810a87e322242688ef9008a3e944db82ef07e248ac44d8a310fcd0fc64db82ef00e63be402288b505d60fc24dbc889099a13440398117008a3e941648a4f05f2273422088fb128626dc5b984fb03ea1d0c3a68a771e921f9a53bce2f106e2fec1fc914f105e38a2527c10b1dce112a4e6c889099a045c0228fa5139a23ea085cec1068205040859136939b250c10e89b79cb62fa41b88be6822f045c221888892f71d9413f488d871622324bad02b0761226e36986c50ca5225e0898278911322d40228883876240ac460483f82ca20fa409c113136d1e166528cb68e2325a41d343f191823214122829102a3226c1f8411782a20be41f388b500e61334175854d01a6226c7068bc3189233b470181791106000c38881170f0a0d220a8c0451f4a0be417588b50a9a0ec483388132056054415d811312ea0cd413c415182a23122409c2f9116a15340228fa505d601cc1d8844d1026015c81588c9044e22cc7688888902703ac07183411d82050489b88130bb643cc7fa825a907f12649124813939a20fa1f8cc4919da0aa46ed438b85ce224a17ac25f1ce6098a022d05b008905ae16d816b15d507e62b2838a808b011477c807301d600d40fc812708360bd42e989e5146e0adc52442f5808a00d477c8a51024e0bd403981f901c603ac038804d0d8647ec798841b0316398a17ac1f9116a1534175889b1b2107e602280351df2049c1df8a5100e6038c0758071009a1b0c02788b505f20bbc90b86150c9e3b7c53b89a912f605940c586c909de13a43d58cab0b12097a022c04503f242542db41f985de011482f804d05ea42442748ef9006e2cdc0a78072808b07e417a80450c92204a022c1f9112e0bd403980eb01c60d043248cf3088e01141d584cd116a34dc1f88a4f22960ad4519cc1f07d230920fcc89703f228cc47d87e51dca05b49404a3385de07e60fc889705ea01cc2db8a331983133459088fa9467193c30a834101d6038c223814121e623ec3f28b2110fa117c4e286c9094e28cc35341f985ea33042db81f905dd21f6233887c83f30bd430a8341116a3424430864b124a33ec2bd868d03f20b52684c341112e01cc68487e51642133422381410216290a684c897116a228478889368217042c8794897912e0bd4660c649128f191492d4897912e21842db414f81d6038c1a08615029e43cc7fa82970626098244bc89705de16da44bc89700e60bd41a08443116a0ec477c843f01d6013c7a1836d09da286c92d82cf052e3f1c18b8976912f389c1d78371184233046dc48139df239ac0b68d7887970d0473c894f03ba057c25542f585ea401c17a88b50a9a01cc069844f099a0f2c44b889b1b5e30a46e583f71025225e28785ff0ba2226c44b43cb8a9a2c8479142f5928e42544a383cb1df239ac17a82eb1af10f2e4a383e7116a153403980d308260f2c44d88139a1226846d78bb31852372c1a4901310250f2e4a38403082626841f388b50a9a01cc1e5889b1b5e2ecc6648c291b7e372c6e28507069203d48454f0d9cd6174461bc10702064a6c14945b7986e16da4a3c8b50a9a251a1e5caa1137a0f2c0aa49479c4e226e4a3889a9a9f15941c847ff8ffe353a4ecc6e90ca5250e78b89d9128535e665d8c1b055235e22b2c5651e193c8e7a58e269e270d3c6888391080211ba788c5331c4d29de1a08a769e0b30846dc82bf1b3126864d0802f00562daa777c113184d3b8e3248ed5a04e1cb261bcc3717be0adc6164cc185823302758ccc30582308a746c2bf199934fe0f68d3e9cfb48ac74d917502d9389e7138cc894ef29dc16d4aa395461cb2739c245066d29de01a8a770aad390e9438cbc9c7304045284e3383020a5a713cc290582374a50dca1b248538862c38b489bf740ac3834b7380622dca67dcd0f1699227662c8cfb0582388244dc89d1135276678b89d907ee39621e5c3ab07952a861cd8aa1171d37de37486a89b1b41840924d6386824812625d023189509e613c886e9a6f0ec422188fa9a1f13ac273854899b300ac9524b73805200b45b949118a662442655c3b100b640ac8d983a69953058c7a84c6d809e3d0a625c05b2392437a583c6cf0d9217744b44af58dea3baa54cc8b315d10f461e88b6294ff144420c8f5c94ef07b42e94a598c6a190449e872c87e3361c60d83f11b19294e2b1872c949f32fc66283f117bd22367dd8ed1111928462b18b4c93a3071c0d449cf89da0f924d0cbab004e307a4bec663222125d66fb8dfb06e237d244ec5330a62227242ac43d11f909e642a827910bd250e71e83f91c6924766608c9123d21e0a472ccbf11c30b046d948c58c323eba45ec4ef14a501ae009806a91771b3c16d48b5812a01ca44bcc2919920aa46bf488f8da21562445c7d91d1a4312439c5451ddd19fe196867e8b27164c8b34861845a2f62422c2e920490dbe2ed836e907b139c42247ff805625d2103c20714b10cce19987fe8e7f02541d8462b8bc218aa30ec0951e2517d619385f486570cac73945b7983632ec1608d948ab3160c6698f5b0a5109de13b8892836f0aec15e8c4c82cf059c0db4485983e32fc1548d7a88d720f444b43af9b6632fc1608c1e875b35ec1558cbe812b0ebc04a416d9dc6224a0a7cedf2551039615e82a719b102562358095029e18540b680e5075a0b544628141027a)) (q (ReplayFast.packedGroup 6 0x23aa8d1cb0b168d449e17985810b0e0d0430c819f224d20667b288189a7334e406580cf06d145562f089de9ee73dcc2274fb3884208827ced1551b95206640c84e51f652ff619a81ef09421bb45fe918521a602cc1d381cd019206b408e8f9d05e546566b182f2a30b416c5705177a3424aa28b9cb4d0ca21d3a655c1951955459e3a78b4c8b8b17148a7505d81c241728b1c50922b71a14348878082d3072c0b491a2a2b319443c0514fa056096c888914f1f533ea486f515780b60e9a8a7c08b074d3dae7b5826ea19f433c6134ea58b02161c2268ef91d4a3112899ce9704b5449e45b8c44a213133411350cf95ee03645bd49df93be214a862c72d0ac6096a858c6c304a142360f78f37835e3cdc7a8508b83e22432835c0750675419e6d58db307d636b282fc1ef0359416e8158dd1076941267b2805b0d5d40d68a583ed22b140be324844b209e290a570c25b0dda133426986a91c7a198c88890df01160e9c07683b4805f00940178ae0904f08cc17c418d831a209a70ec19f1c39237e07488df241103f68b680f101fa03ec90450259eca407e061861c90333d9440c916304dd404e1fa8c4ea0170b6c1775005991e3c042ee4fd5988a1a2c2ee8c8f12d2481a18dc31b09953eee25192269f5b409c93d82f282ab072c18482da811b02340aa4f9d942a049c73c80ff05b528be1a0836725621cec517836909da014418b48ab859e0b4442bc31703a20772196c857065a22aa7bfc31705b53dce226840506c610ea7b4c34114863ed41d086d09ec72d1c4b38f4a8193032491c4f4b927a3a7c20e4f31a3a6047c7fb4f2390ca3bce19388e69c7b1b048fe4e3586c2186a585c07f057a2c2a0ccc44105f106360cc818d03b923ae434832711d528560088a149c63148445b4e1d909218824cac99507de267a70ac51b05c1340e2c38f010d5131162c38c4488ef240423b88fe862f077418b89ca988b1aa43648ef296ab220428284fb1c790c865aa83211a052d2e5a58e1506ee3872423c8471889341642b84891155340e6818d0a988b38c41f58e3c96ab34948ca8d0496a3396471a83ef1ca122b66228b5107d62d5242cc85911593c5e5fe92549bc3059423640e581ca3782190c3f507d2348218ec31d05263cd44ad431d86420c740e68f3514093c462f78685130e323a151c07d195903960728d25054637ba77cc6c70d9e1b4c42440918ac2024261bcc3705293b9e4c384f0971b33e45f28179171938a6049831504a115a62b48efc9b4f064c256407f80fe369c71483751c792fee3758d3694a3294415c82a11861294662e829f1bc517162e28bfb14a13b4620d90a69d1b0e8c1c94e7f9e021a9a739c00903ba0e4c064801a9ccb1bac7a249bf811626fa528c5c514a1396e07f87989c5f149c0b64e0382da149c5984ddb86ce0da427591329b8b11041b44dbf845608dc4494daf845e084c4494d85a1b63b6a232c42f08c935e604a8d37a29a16fa68dc361088d2bae18a8aea9a13472425245658aca3bda0c3c13f030d33b604a827691db43d48174083810623b2625c09510692c6e0498c4a830f03340c3434b8aaa0d2a448c8a51156215c58d889099a3074c9554cb7882a12b2617c52915c90a9e15382bf185d32ae08e81890012006a652d0df25462372624c5ef0bee13c2042c08501692fee12684f097d3166c8164be7801e0db25eece7f03e92f0e56b800d16652bae2b5866e940b040c14a49b7a00a0e9a4b5c095076521f629192328c67399494289b6844b25ac319421990fa0772109c213140a08641124a778db213c216cc61905b1149e6798367145e149c16c4a519faa13c2310c41d130e1882527c103053118ce31f8633097a1d5c92049cd9a3633824e5c103052d26de7328d84916b104c25648b38956334421048b18a9e03423c2cbdd0f0a0aa41608d56911322241b6416b82d64aa244dc93d1699225666a89511de52176167830903b905ae00c816b03b90cee42e833a911b241c196886491133c7c4c3419f8d221a146b14193833e064c0ee404580e6039c0224837a37611ca321c6152551136e332846e88f7066c0c781dc87e30d04081903482a313947b9414f852e3cd43cc41179d1a2f7a085c01b0207040c23d40718b2e14a2022c8b5008a042c01a80710a9a3be40938443110501c6085803500e23be4093921724b501c60858035029e045c03980eb01c6042c01a8ef900e2294402686c302a247ec20d908d21e6062c8294151808a3e94085803500e2013403980e301d63be452886c3116a416c177834121e6062c0b28cab04b5045e0858035022e053e77c8126822f042c77c8a5100e6038c075803500e2013436182f908361014226929116ae3cc43698e63031643ca085c10b008a3e9485b8073029e42442748117042a0eac59b88b50a26401c22182eb1df210f444a8e331396136c32183590b5622c20a7c10b200e042c84a8b3700e622d482f8045009a3be47d290b700ae10440a7821502a210fc8fd922b1d36374466a88c9116622320a8c927256a0bac35f86cf0da628c40a8414f8216045c2749090822f417c0268ef920b601cc01b8b3705f2053c177410b911222d4085829b0a9a3be408b84cd0c8a11041f0835b91f6089e717883707f20d6a085c10b05de496a085c89300e60fc40228fa5022e042c32482268217) (q (ReplayFast.packedGroup 6 0x42848634299809e428445e8aa306da10fc8254199866e0cfc188409b82d2011404d82ed0c920bc414c81990dae1b2436080eb01c60a8c22184cd168e0eac6fb8f35066a01d450287e68547038c075806907620a8c1988335058e0f42151c5a501c603ac07386d70d921b0436785810b0e096c4b4866b122a25dc8d982c7206210c47ea409b85e20a640b4804500ce01a42c381990d821b3c069867105e629a426081f1054628bc07380e3075613344d28f3520a24aa403b85250d3e17fc20d892d07ce268404d87130f921242292c6d71c7a0cc419a89cb07a346dc3f342f1853205a402280671e860662151c6cf145e02820ccc587033218f40b480450532019c15183ab1b8a2c2c22186490dd2039c2668c45066a01d40fb88fb10ca250c1b8899285470a8c2c381990c7a05a40228b0b039e14a414c80690c921ba407383b10b8a1a8c19a83d112220bc421043d183aa111c03a843b05e342ec3f342a382d2011414c819905da080c32480d301ce0ec41cd82f1067e07dc88583d104aa1a8c19a840907ce10fc86384ed05260a8c4cf88090556262a151c02b06921e2c38b874b013e43a44d882a2881322bc0fb844700ea21e4216911b11f50f4636688831bed0bc607380451ba20bb431e8fc71fbe0f443319111086a40c20ccc2f103321bb418f896285e30a640cc81690c7601120ccc299089e11340cc861b05e1066614c90f702d2113421a842d0866113c022806700d216042c381991fbe0c5c2108f3105e6155c16d43d181ce16048798fdf0cd6096a14cc169008a0a641dc83d105da1924220844308120ed426984cd074a38f4198833500ea0b1c3f344098a4a431a1e8c29907a20ed42c0858715c10f460b4858705320ee463686c1008a0ed426685a50b4225a41ce8e3d01420cd4179926d14b63da447d842107a23c2c3f3429982d201142c0858700ae0b741dc8b4b22fa0bb4324844108860a645858343067e448453a862908120534390876b2316239a14ccc39009e34e486388c700da13b4929868b002600d414c83e1044e088450d4b4b87721bb40b4831f224e1bb461c85810b0e013c463868b222e416c4be8685169525f64be86a88d1716042c3868a969733fc70e4b47990a095486e4b0ba40e12f2577c7c103512b862d08c49205e0bca534c44f089a050489b8a4312e23a9451ec331105128be061806900ce321417982472551258e3769126863f16042c3868d23290bc617892c5191d0bc60b483b101ce03ac07183a7008a019c03485810b0e24fc178914f04b6198c125831f14d2180a488c5871d02155c802489d87563712441c33f0d46445c00c8291077e0cea345c6a3222e066231dc0691ba243dc376804f0c761a341d58aee8c7707c402783ab01ce038c78a825a862f1a44788419f886a11320ccc68b0d2e21244c390c682d30c5c488850902d2067c85085891d4e258c8bf855f097d05a60cc816903e22444376819f113a13343288e091ba218ec05480af01c2142432885470a42220a4b1c1f712c60dcc51e49859b72435c59c463ba47e458c5704169922245cc488863b0ca205a20cfc19f122118ee48885090332359c44e83b1018a18ec32885472006113429083a70876096c0499061137918ee488889d0a4618ec8bf498392ee46f2488c2332331193619f8984862f066418b864d04b248fc2e3889d8332142412c923f0d771a3434c91588c9b0c5c8b983170ca21aea31dc63b0c9a191c28481990a463c0444e809704ae02c46428f4b13020a048b681012009227631d864d247e096c25f8f4b0b4a09b430e46bb83320c5c28485470a46148435d80a9015e03a40708883a2ee0bca0b4c19901c2142405780a90a8e148c801905d21a605a487b85090a8e148480188b71b191aee8018dd10a12151c291923f22c62b8428485470a42400c91f88b704b630d429183b1018a0e9c6c6805a87270e4c1b48aef09da19bc216846c862f066418b825904aa409435d431783320c5c12b8233190a230242dc26705c11aee11988c0862f066442d831703e20eac86280ed214246348d1431790b6209c11988c10466096c0cc8c3518860c5c4318b470c92432c69c843f085a01d450e846d113a2d2c11389110d75216e413823304b6158c0cc8c35247e161c374917d110607c484580ed017e094433189e91ec619245854859830e113235dc85b10b10c5e7d182451f99067e291865122fd06660cf8651033e1d3c35d819f0a120664801874f05e31a3434c9194833f0bc40cf8b3104661fe20cfc827033e08cc18b48eb945e0bba18bc64f0c7a0ee485088bd076a134c79683a107460bbc805870b06820c5a450d15512550c460ee831108390bc68228198833f066412a85870b021a7c351868d0d320cd41dc83b51eca067c22180750882415c7a482330452089c450419f833e2cc43fc80a12329067e74f8d6304660bc20ccc1990ca2067c8b38198833f066432883b507721bb42c081990a12151c80184ed0a4614840cf8bfd099a4614354912b0cc6198414b90d3074e074c4c1419f833e0bca0ccd047077208cc3fc8b3109a61344475819905f218f41778341145e3d2c1d190a1117a3cb47bf48eb8772411c11987f909a213342698b3125260ed41d182f9088619241778d03068213b492988eb139641dc09c91dd1cd202cc09348eb94b6) (ReplayFast.packedGroup 6 0x24468c780ec82d70d040b5484383ce210a126c24d04b9243e0d080f091ef12640d848ef880e451c1f244c3911a130c48042f185e228c2476cc271afa0ab46e748d9894a27145c2842d254123464dd846c919f24f477348cd87ea0fa46e448cb9076436448148b19e560cda457c48710a5049e01c812682cf00640b382508caf196432b88f6915b3bf4899408b84a23d4404592a688f311e44274729883a14a433243d789561ca41eb40fb824e425c07d48a19b860fbc6e7489d95da31641118be4908f211c5a8488399a247ea3a0ca5922051a5e2ad87408c4b160434b8e20841f083c31243dd839e0f72440c2111195216e82981b690af191476848398dda20e22e2c6bd0b8921362d08e348ff715b471447e7816234fa3cdc0e70f35130e83784c28fbf013c78a4437886e2dd23e0c5d115511ea600792c88c4b16ac31247138d2a3192271c3eb09c51b56285898e87bb07041ee467d811248ea2e2c6c924d51646374929888ef11dc47d4525899e05f40bd8b6e89ab3fdc0d7411f823e047400d44cf987e37e40bc8bba81f703ec21d449f8dda124c90942af9e9a42e20dbc1b7055e127c6308be4893f0acc1588bf4836f27340db8cf1057e2f8a1f9c6bf1df10f4668286d4855f0ad415782b718b90efe4568b52875f29446eb43a582060a421bec45310990dbe3d48864864314447748fba863f2b5456982c115bd0c268f18c86852747b419b426d88860d320d2c09b034a1444204834c834b06943a78b4d013614441a8801120060d3459383b920b61274376831f12f906960d282f884432b9c61483751841069604d8b37046505a66e18c2707e6373a0aace3d1d4d026e0b48861008f05a4022809b1dc6011a0a6d21905e5011e0b4804701ce09b4110809b02aa0c2412a832f05260bb40a68321034a289a190c3411ff243ca0d2c139093d05361768341064a038c07580e700ae15bc16e810f034a062c3e090f3028211341d592b306fa053439087a306423f044664321919e3f84487429382aa0c24197809b064222f4149432184421f9c0b4804705e60554184832f01c6039c03480d30b8a080c110809b00ae0b741b786cd0dae06940b983a50886425c19043a5821e0ec41d383a5087e10142c88a99122e23bc48f88d918d224a21d2ca15212e16444de436f82d2011c0aa830903160bcc07180eb00ce37743e0430982aa05a402380e301d6039c0338069255a07f41848019077d0c261e8860282ab05a402380e301d6039c0348221013605541b78337067e0e9418487e6874b026c1b78337067e05a4023806901ce03ac071815504420e943f34309859e0c2487943a5917a28121b7c09b02d2011c073826d04b6158c335806901ce03ac071815506de096c19d83a50032445c08143a58c06092c148436f868243cc167833a82ab048407d8449236e006436986c50332445a023c04702d2088404d868b074a0554176836f065e0a443f3436f917a0a5419d4155874a05a461c868b008e088404d82f3068205541d78259065e127c1b7844f089607bc7da8a431fea25fa1b7ca27084220a41b78a43089a0f940b2920e82ab0bcc1a083a502d21a2c023826d0442026c02b856f05ba028445089df12561f9c1688155064a0cbc33e87991052211437a84cf1f6505561a0868b0e26058c0aa86f5099e13540d643a582d21a2c023826d044200d409383a50813110c1dc43a5a06e012c026868b006a049c61c82f306820e942029137089a07bc2a786c307ba44421d2d0370617065c0c5854e82ab058c20e83150772096c0f7854f118d011e0b48221013649b402382ed0d1614943f3404784da1fec2048255067e05a4936809b0d1630e4179884b06161b3c364917102aa404416783a5008e22c448d430b867e0c2c19f8a430fbe113422584cd11d910263fd816924da09b411082dd05e6102405083ae874b0e9442b81dc881344c412d805710b6113422584cd08420eec20483af9c4e3c141b883ae90b70cfc30f8a43062a46041dc485789a60ee2425c4d10de91fee0b4826d01360cdc3fd913104b51fee2b18c3904a11dae1fe83a68a4b22f414a426d84da0954292827084db05a4136803304ae3dac642868a8e2722f414b449f9c2e127c45e844b052e290a314c3f9202509b66fd816904b609148158343013622f482d8629076a09b4009801701d6272c95691b706751a2e00990208c772d5c22546298b4a14941da860b848e180a2e2cb551102342c27b8d068a4b32147474429940605e44d14219886210bc10c4409925629d478384291f2d0f4688b842486170b44185841c8547012442d42999636096a110c16918da026c110829902d108861108169009e0a8c44e82a302d2013c04d90a106da10fc1b58f2d219201147c4864f0442034c10180e707360f4420481731ff243cc885832191f607dc4ca8fd3064110260b490a121923cb4027836b07360f4407580e7018a01146e881990812096c879893d0cd50f4625289c507a211ca151c1690442026c15183ab21422e3a151c169013608841518435086605a402790a1117a0dac06280eb05e61bd41a0885705b50f4636690f28623182c099906885e30cfc148422182d2013c03680350136015c85083b920b643241b684cd087a110488182270442212c4688939126e079c05c858f0ff50b1e1238f6a8547)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237a26ac39501a647c4050866e836b01140ea8c95086e08b4295805706ae4b0c2b584d5066a06d4393466f9b26361c65d8ba71b1600c475642998532096c04988c5186d15ae48484d5812a24044828e471386238a21bc1d5008a08b493743978a3a01241cb43479b0e32ec6c78d95061f0fd48f341d5808a08b42b58437089633cc04a83ab0e0e1d3c18785090b121bb48bf852101c6400c64b90b701ce07c40338069040639bc47d81d50f0208647ef86810d0a089c26a828283ab034c0ea81f7131a29c44f6843b068e0fdc7e989b902e63dd221bc56b216e0114116820307ce10dc1a081f71cde17768f389ec886f10f404a83ab0e0e15ac3a7830f0a121624376917f0a4201140718a2b200642dc07381f100ce01a43c08fdf0d0a198433184d5080e44441418420861f02542b583ab192e42dc071804503e214ac02b85dd0a161c1c389866f008a08b42b585dd0a16241422588fb19e639bc18785e514f10c3e2b58045075642dc64b80950e9e1774285844b01ce097c0f880e30e0e1c4c33584e50b4e3a5c64a806700d243cc21b830f13891c4e033806906861ee46e8801b0d9e1094082868120e117761d5804501ce097c64a856b012a2c6464b90b701c6019c03480570a8e45a458085210bba0eac12f8e9703e214ac04a8707061e19be21e88c311f239dc47e430f84be0c3c36686bd012a2c643a7844b043223ec546866f0e2603ec11345dd812a15ac2a385211632038c0228b0122d20eac74b874f192e019c03485dd10960cfc0ea825108761c1c21e8019215a0f8a425c0951095177604a83ab0bba212e20e86ed109517761a092cc8ad70eac0718045045a07c40338069012a14f42a186f1110611043838645088618e45018c950bba15ac2b3883d0e164b322eec0950a7a150c5018e97216626445028a2f06860d0436b833f04a200641ef82f10bb928be04a841d0f623cd42ee87b91875281636486cd061e17646e891eb0115280e2b182551a061622441c045190a1bc42a1853d0756039c04a844104be220c2b08efb1dfe358c9664883808a08b407383ab190a110403488832599278e6d991e71999273636092b692f716d44bac4bb257924ce04a914c923f1424680917e9177148c564485987d2278a423c41d05a2256a31dc63b00d92086266896b0e0d1b5632286d4828710d40a147518b0a026a30dc42d0c351aee02790368d4f2134332464d96b6003456e45c7970e2b5c1118bb2877f0efc7128846897f36cc59c83771ba50f2e69e8a971ac1029e50180a681fb1afc83c40a7829e02541198e83013608cc05380fd104202fc0f6890d012a098c12f832f182609448d984eb126503f60a7828305e608cc05380fd06de02543a784e1243d0dbe04a897481fb08cc0a780a704be098c22282831d0602541d5908b097e3cf474b874f04a21d6c7c88d3106dd029e0a7803901c203a407e83dd03ba029c6a0431b834203f20a7c2330ca2053a18cc2f10675053e119831b0632359c0a78095139a026c88785210a46249a18dc14f04c60c6632686bb046602543a78b191ef602a40a780af05e639e404a809b04ba038407483cb2412171c18c83130d4e1afc18d46bb8466053c04a8f7b0136193405886ad015e02a442c844e8c9b03a40708233029e02547bd809b04ba02bc054874f16320eac1798e792412171c32683131f4e290c49691a68b8f3d444e588bb1ba10e5e3db826712f61d420a7c397046602540a785090d75053e1cb83310466053c6b3809504be3ea425f83b10ca240ac12f809516321d3c1798251002a00647198a4305b6427436791f0897f097c1988d67012a07c484586ed01da0ff405f8c1304a212fc2738780872f08cc0a785c71ace025412f839703da208462187e7017e304c12883fd097e1d3a1cbc233029e171c04a8d67066e060450182f320ee151c286921f0302290c6b381f1123e0e5a501c6510465053e11980950ca22c6405480af05e639e40a7844d14863fd4904414f815202bc32882f31cf2094c642825901620eac50183370dda07c404a80e1099a053c7a74a03875607c405480af1cf2094c9058ab91f4e41ec8d3885d148624b21e7c6b91a190dbe1b783ce90b302541d88f7b089a038442c49f18a22026a0a1c0530285277e0079182939b07c404a809b164e460c7cc890d04b600442b1825111d220e633188388f8f3b2c21e87c6829f0b3c081814f051a49d24e2c4d12011237e86f805b06622bd242cce7b030e237a1e5c0a901d2038417983cb1f4e025442c83b0937b10c457849bb8da22bac20e49399272307a4d2c4531d1113d627e84f51ba5268e28d8200933f044c432499583da24424c9c6450c6924962a68d0f0a12249467d917d116d263e7bb8d08930f1b0436486a6860f0c1c1d247418a023e4c7cd469d9e5e18da320c98706d918d658c90a68b43190431a893d103e1d042d0868512bd189634e8624910b198c75541d1811e07442b58884931714c4316498393e23b024bfc0950a990e266ce8d9f1b2e0e246cd46218d0a1a44310494d929a38fa0ebc4e503ad25f61f9843a92c734e482449438d8a403a49ccc2906ee2b9a49bcf43166124b68e882329257026c12f49298496024c3b5491fa47e30d44c14911812a244248dc9171a4e13f4694491789f613dc27a8d2a922b348c72c82ab1bd9) (ReplayFast.packedGroup 6 0x493a14cc50117b9055604884a102aa489a11ac34d069e13945f342079076230c4828299120505560aa80fb0122134c37684a1035e1c8c19a8955016606b4355867d039a3fdc32f83a706ca0d8c7f98c49089506be07d84a1066a1ab20aac3b5012212849084127a3420bca07dc3350942024407d8f530b0a0ed207dc0fb0936024426986ed09420ea419a81b123ba06b459381cd039e057c2c387510b0202cc7fb812702aa0c5c2f7871082ab49542d08155074e1b3c7ac415587420d8c16c87570c41049e2c38155024d03ee04884d30942158473383350359024607d82350ac2399c26984a1012243ec2d6409181f608d42b08e6709a61bb4250809109da0cd40d78d03239a434a048c0fb073a0e6c1ca82350ac2399c749809109a61bb4250833508e6161c64781af0a2e025c869808900722a74330849f02023d046b188491cd6006c21189a703ee081c404804113621d0c37c874d06be080453582cb14ad103e4de81dc846b03ec11a86ed0e46016a11ac0fb0dda128411a8a9d066a250c7f6856504c108d604886ed09421c8c2078f470cba1a920b0d067119a228208ecd93174e1ffc6c3409181f6128420d8405153a047419a84d309421ab404881ae823b434c0d086ac81f71bb4250833502c202c401c80ab0bd216141da80fb023a106c08f80c91c7a049e6818365074d03ee19a8161015617a42c380390b0211cc46282570b0a02c41da8f65046a134c37684a101f61b34354863504620b8c3fc8a3681f700e4093842508960e8c1f980fa8bd308d423983350dda12844aa89430d5a106c95e8dbf066a1284356841b02c202c421bc68b151d058619a8263066a161c2c085850936128426981af02be17a4734904d046a11cc16c816121e2106c42d4161835e0584734811f255a112c21b8dbe866708c4022423589a6110c25083330c8a43c419a8473128e181495682348c0b02c446382388667134c22184a106660cd423986ed1c7a1aa4366860488e70cd425084730c921ab4749875088e70cd437684a108e63a4c3a8895512861ab420d92bd21e240dc4134473a3a602c4239463fa47e029a302ce5b1cc517e60738dae815b02b473445e98dda1284202840f1e2d16c601490cd159d15f6324904e8a0b074c4db44c58d8a1b343544473986a3fe402243ef915630da1edc6eb0a161a142be85b119fe29da1d8c50b083a436c2fc437f9dca41fc81c437b82b23e02151c96b076103763709251037603720a5c13305be052a14cc0b90b1e09ec7574269a21a093e88391ee844b02ec75487bb0e3107562028074836b2cdc04d413796e63362002c04500d206d42a18351026e265c0024137826e075411280eb01c6039c02281b50a8614f40338069045a33cc8f5864323f6072c1348bf10f9e1dd412f8c951ff6093c11d8093064a26448af8a0508e6239c7cf88fe83ab0754147c1e91201089609b856f0a560894134c09512050896637858b0b1e3744461413783aa2402002c045045a06d429e854301ce019c101809501a6001409b8f431f12089431f8269051e097a134c1f7131a27b46318a22844b01141168137036a470c1ab80050a7a039c101852b00ae034c864843f044a19bc0878268851f12f444d42698f2e0dea112cce319e233a41f788fa826f0014022822d036a039c10180d30c8a0dfc03b82a3053100163028137000a1b5c87091f0800b01141018005045a06d429e854300d2019c0738605026e09a48f3902b01d6038c0ea82250b3a19ac4bb86450d9e0f9c2238681086228544fa4269872a025406981f7177a00a4112859d073a37fc7568a651c0a1c5440f87490a0a07d2112d1f1044a024c2b688dd1f52016c00d917d0cce0a3c1ed4137800a1814022902b072a08b40da853d0a86039c033809501a63d0c7c489ad04d207dc5de8dff097a00a475681371c0909a64d681b51f1201140338f4306ae039c2a1853d03aa01a411682030a56015c28389b100621d2438a837b0f2a1f54134898d0c963cb40e890f284d3034c7e9809f14ca05cc03b8a6f1212006c48084bd25a21312002c605072a011411681b50a7a150c0738067012a034c4f68b8b19c600ac0028f431f1226b425e8ce71d5a33bc09bc8bd20a9001602281b5045a32ec81581d5120227ac64980e7171627b41ca80eb01c6150c29e86230406034c672864519e2001467481050c0624a4125824f08622ab404540058a06012428e802b07de170c1a487830f161e1c37c874d0f5e1c5c3f1835f047a20bc00280030bd204dc134881b078d18160ea873e85471414151860517450dfe06980450406039c1bf80eb01c61c1c28282a3144649ca151ca13174e2ef45ce8bbf00621474151470781d6038c02289ed24e50dfe3378cbb1716324c6728ca706fe43a428e804919421eda337c7070a0a284c33745058a0a141c70347079ab60b04605466f978a0b045b7456b84be469475c44d583ee479c40444378e9e14248bf91b51f550e5e6c391e719750a666728cbb194e0e5c64941b5812a2c643a781d5008a01a41168203216e039c07180eb076210dc0da850922fe400c2c485210a4647c414c82551fbe269c0fb8a371446263453589ed009200c48ea41b5886e011404a81d5076240ac07580e301ce42dc58c806700d208b464a825f036a13541ce809300b6438400d894f251a)) (q (ReplayFast.packedGroup 6 0x2661a880110026444479f8e6b036d000e6568d2d0006039c0ed8003000a35b404c8d5f174a354c4e087490f1205bc01884fb0416034c1a48fd307ce05cc03a8c0f05820fdc6b88a4b1ad5076e00180051ada02646af8d5313822e9407580e30e921c54022803109f6082c0698a291aba3f4c04f817700ee49cc607416f8006001e002833280072c9400380031ae243046af809506e60ddc6b28d6d0a46002e2859114800f2c94003809503b635b428586470a8e148c6b2837302dd001e04a8a29014e001c6b88b2506ee002c6af41db86ee05be8608d5e828b191c2a64099800a35b410580d3166e039c6a98d6f174a3e6c2d580878e8e1d94142400b9d260b04607400798d635b2001c2b71ab100066c18d3519be08140018df30a0200043a189c11f9e37947498c3c800300046f4809919be000c6f985011a6a08143d9874d0f5e08f46f38acb21960e6c6f28d570062155454a82411772001c0058f0905c211446ed84df08460f242168dea800305145dc809919be000c6f985011a6a081404389c103ea37940008f7b1be241b476287ea810f05145dc8099000637cc69a8cdf040a1d0c3a487470f661d343c487f30fb208f48368d571bce37c404385231ef63794894816f1e7a20841b38def10b237ac8c687a882df05145dc80031be6337c3a387f320da37c47bd8de51a6a081453080990e861d3411e8de72252479c2808ec90b52154c2bc878d072a40ac1c0888708fa08bc05390e51bdd05160018df319be140469a82050052076c7cd409999be000c6f985011a6a081404c8bb91f361d243a387150fe605146f48b5914c9051666f80031be634d4102809917723e6c3a186f904ce355c1328a61219615b458d8e9700b6024c66b8fa91bce20041ca816f0a3a01241af8423028a37948f3837107ce37c42bd844a828b34d466f82051f361d0c3a6882f059229841ae8df1216e2cec0a28fdd1bbd0d761ba8b3b006e3c4a04ccd3504ce355c04c8de904a62c6a04cc0031be602646f885ab1a6a099c6ab8cdf04f63794321808719be000c6f985011a6a0814530840d1f9e2cec61e90070fc20f7408f427b8a020d744e040999a6a099c6ab8cdf000637cc2808f7b1bca27043a387f301322cec0738253163637a4764827b107502667bd8de501320dcc6f3409999be34d47bd8de513821d1c3f987490f1200c41338d57000637cc28090cb1bd23b24792827b107603a407083e714c202c494b81191879000e69a80030132099c12b8d56813334d431a8b3b008617a42dc850919be02646f289c10e861d340188507040a08f41708de70a2e27bc90a85468c6b17a466f8d35013237944e087430e9a1ecc001820504ae355c133823d0fb2379c4d68de88bd3337c69a80991bca27043a1874d000608146f88377167617a412b82311aae3e94133823d1bcd0266593800399be2ee469a82050132000c6f285071382284c3a48d570e2a19bc31a40038132337c0148d350a222cdc7498b0916763e6461e8def008610040bc8deb000603d4386807b1aae095419d409999be34d406c8b3b166e37944e087490f1208148f383e701a6298404c8deb101e28ec81b8def009601340c6409999be34d406c8b3b166e37944e087490e2a141c1028099243616c46ab8de90cdf095458d409999be34d406c8b3b166e37944e087490e2a08148f383e702e6026471c8c3d07ee254c6f78de30d462872321c7470fe641b231acbb919be29946f44145828a3a0c61e4621800a01ca302c45b00b517a63028a1919be17a46f84605812a06d22f4cd83043a2cdc6f289b10e921e2427d83711bce013c35d88c7187a30e45dc91911bd216c408d8a2487bb1114025800f07ba06542a744dd9f361d643a284dd2209066e0cd8e8d08f516b6424864087b320a489b83d8822f390c50481168b43142c3228413064247022cac5550aa635a22c0cd4f003224ea251c41d12be3ffc0d944a181222fec1dc406f894202c4023809100de0ee2250c0470df511ce03e8ac31fd23f62153c2a72336313218bc0451c89011e2c28317035e06440238230862f01142c28091077202440f680b1122106be18b84730df6144c20b81ae893f3cbc8d94473866a098c19a91231f710ece4c3926886cb00148d64363a2d63b720c8c091032207b4058800512210c5e18b8f988323064404883b886a7073c4e843218d261a1c3ab8a76862f2c9c19041af81660d4a0ced0a51b5d064604a80910766161419a8263035e0c5c2518f550b321bac19a8097130206444ba8d46832306bc18b84a31eaa025c4c0819d032202ac2cc8585066a198c32f8c4106c607741d3923710f90d8e06790ec862f16642c286eb0e460cd435686ab244e142c780867d0a463a741d341af835e068c2c286fa83f7142c0eb854a835f0cd437585851e8a1ab40d78a9b1b5d06be2c2833500de4b4c11682f880df0cd40d786d7139a07ec1318095033a06440378dae83f70cd44c385950b2e3fcc4e684a30b36097475c82511eee17448538230835f1bac19a81550b7e098c7a290db0346118c251897b1a8d055604a80fb80e636ba048c6ed01f6055404881af0c8a17c42f581fa82bf43f487f409182be03ec04884d30dda128419a8955035a3fb40e8825c82bf055407d809109a61bb42508335244e02cc7b881ad0d5a3d142858a6702be) (ReplayFast.packedGroup 6 0x1d0c3a3878d0fe62b0c113847d085a0e041ca8366819300a4646814f019107260a78afd003e319c0438373224a31c20a7c01f18ce085c645814f1702072463d8089154244e20e4cbf5042e322c0148c8d003e319c6028c2d0b5609ea0a7cbf5003e319c0148c8d09fe053c64381c9050a080410e8c7a850b080c039421d829e2fd410b8c8b003e319c8f38371044e31c4216839b08ad07260148c8d17ea007c6338031042e322c27f80d3008a080c61681f523ce3f4c2d581c8829f085c6458029191a021c26683b9008a080c1424029803e319c0438c2d013600a4645837706e22bf463882311f4900a610b8afd010e007c04d8c6706e631c411789ee803f00a400f8217010e276c61683b9054640ac460814f045d032657e84d7185900a600f850d069a021c4ed8029191a13442218781221e45a436390a10322198c7ef8f2318b900a600f850d06a2003c1a6802918e2148c7af402997ea140400f850d06a2004c008800f1ef62e041a6808713b62c2421e84d109a6110c64387810a9a1d3c1018f9b040230143a18c7b0e9a0e44234838f105e0e7c1648d2e803f021c4ed8c8b003e2bf401b8bf509f600a45c08b27191a039c7be8fb907720ed42738e910802134c6438c810d1630e446391310a9e0324026847b0d86399c8158c5d04a231ec33d89a5182d00a600f8afd012e322c0438b37191a08740148c7b200e0b8414283b5073a007c57e909109ce00dc12f805b0126100483f868b205a0942142cbf51f361d1c3b280d3185a16ac14242e1803e352457e4029803e2bf45fa8b37191a08747cd87470fe61d2438a87430f1a00a464584fb0705087600f82e115f9080603e8f9b0d06154c2d884810e81027e27d87a10f1a1d2c3f8840b0a663b2200fcc2d003e2e046458b27191a16ac20f8bf4803f322c00f80d9078631ec03e809f0e2a1d242068bf483931d1c2448e00810f072457e8c2d043a2e0406c8201191a16a45fa821b010e42ba10ecbf5043a319c26e8c7b1ef607241e18afc89bb072457e8c2d04360804536802303ea1d1c3f98c8d0b523b221e1cc8b06ea2b2c638421d83922bf4616821b040229b401181f50e8e1fcc64680950b52276c7648c7b06ee0dcc6458c710a4622ec8658f2d00a2244c23d825c84032fd40e48afd0b72080464541c997ea085c64581c9180a082c0278c710a120134025800f012a16a44ed8b37191a0ccc87f908102560f0c2738d11190e3b6c10e8b81122611ec62e867b120d087600a84fb012e137427086231dbe0bca0e4c1c918e2142401b809500d9072610b8c8b17ea13ec616821d0a5a2e04633802903921d0c3a487470f1a1c543f98b370e22323210ecc2d1f4a08745fa821719162c4c2968c67164e323484486fb15960a8c63d839520da1fc43fb878d0e961d54205452d812a14b410e834517ea085c6458c2d0392479c3a286fd07ce2c4c10e821719162fd427d85a9180a146c29b8623089e112c1d4836b0c364422306d0cb18f5087610b8c8b043a2fd2296c8c717011426633821706e2322a20fc37524ba0ddc638855318ce2b2c63d421d843a30b21e1c21719160dc48488c6685c3080c0224217842e42dc6334217842e00143108203045a2fd46168c05189a27043a1874d05c231c411e882f04ca0b2420f42e197ea30b460289c10e861e3410b800513b6013c63689ad192e148c4638c7b072a2e0403e8b9f070a32342a88509123e162210bc5bd0b6a30b42dc8c8d216e319c10b8c71180a188428e80490b52276c101822d0a7615045fa8c4d136209ec3a18c7b0e9a20bc3db82cb182e000436888dc842f16e46468c2d0b5226b45fa8c7b04f63012100cc05042e010c28d802309f6102c17087430e9a1e34100852d0e022e041bb8c6700762b2c1a78b2718f60f9c6468d110802321c6408b8908a618341e14701980a14b4011821708161d1c3f987490e2a1d0c3c684fb0e023234388837718cd1c46565838318f51c060118c05042e102c3a487150e861d34021851b06ee319c2889183161200446438c2d0f6e305c1ba825518e231748c8870118f51c1e14e80008d57213422082a28b2f165c35546fb8de647e2353c6a710911be628490030a8e38c485046bb918e44c4025804d1d291aae90382f28d5349b41194681a2fa113230bc61718bd19f60e681c5035519be2a2844e89ab106c0528075012222e2251cb07074d0a067be8b3082471afc36386cf094503967fe80971d260a04091880901ca29241558a3481cb03940d081230d9a1b5c36286d304b22802072c12309aa3a4c04b828101c9135674981f70c76025c4048123134e27043a487890072135442c83e707ea425c55e46438906479a31dc203008a25720cec3331b5d048e09183410c7605b409190f9033a29cc4b28377152118ee0918044833b048c310819c8247190c852866f0c86191420d90a50a161b4c01c822f024618ec2278091217919be002822e8c87429411841238072048c003868a8c6b106480345e989960b6c0578d6687b7143c1ed915a8af346c428585cf1eb5137e45188a487df029c17c43c9814e08e21aec6d107dd042e870809302150c5e7ab8f1c84833cb425e866513760b4a102d02b11f1076e22088fc8133161c037858505b2026414191111e7e39b40b7c8c10c65026617585870b0a153404c88c1062d))) (q (q (ReplayFast.packedGroup 6 0x28e419f8f231a660d4a14ec29d0476046c4c0809704b50a7611d811b01ca096a08dc597053a17141a18981012e175408d82778b72232a08dc981012e17541a188cb0686260404b85d5023609da1c1cec913f9046e2d48343067e260404b825f21be07dc01582030a8a046c21483e70bfa0e0a214d1e72226282a1c1c9a7141e131413d89c907f62ad208dc2030b520d0c19f8981012e097c86f81f70056269c33881910bba1a8443284291382141c8f387430e921d1c08d878d0e2a1fcc4eb8383139117762ee8a0b13fa283c1db45dd934e270476b84c48b8b0a74263c9af098e44bc52482c113c9131e51a82a913c90e1e4d889e4853b165c2638387148e095451080e5131207dc4f285070c7600ac0fa87490e2a486c0b985b9225a28d419f83370b8a0a7404d869f068d0e1e0fb8597098e2794283863b01ca262401581f50e8e1fcc3a487890e861e34087833f06863ca41f381e31442437c51f85b104022b0c03e8553070e05cc520867108a22df20f1c507005607d43a487891e521d1c3f987150e861ecc50981e32435131e07285d503b2183426385450c7603942ea81f721ee08bc1a084371cde0f9c2ee460d81ca17541a188ca8bab001491f45c5867e2a1a2cbc5c5225a29742cb8a0709aa0a745394597940e07dc56685c50b2e29144d389c10e921e24545875b1581171650389d30b8a2b3489782a914b9171650382c113a5165e4cc848981ca26020f1c1e31d8e2a545c1921b117e122436f8f670e6a420a262cad10582275a24ec1cd02ca101a1d9c6510b2e0ecc262849d0772039c187459787660bb4262849d0822259c08483b8898b1ab426285878b0e026c0d29091014d0ece2c283b28b03313c2becc5718aa0fa48f3456981620c849124563882615f22aec5bd0b6a49c2040c081203515262a9807d1e323fa44a94533867e3c8c51c44c784ee04ac13e445b88b6131c2c0452d8dce055c409424f849e4472292cef7200e100401b80e72356399c52f90ff00da3a8c1dc450981ce1aea282c1cb0386074c08182cf1e720a42270c4e1095a129c2278b750dd21a6c91744e1882622d4349868716ea107226ec3dd206d0806280820087bb03941ee44d789fe3b221bdc47f06f5133e2dc8e64890703942ea43558dda0d520d9c483036512063678504868b0bb40224137868a04da0f4c1e9108511f636685c488d3160c4f84099812a02621c9c009072511964988fac88c70b4444744558a161f0220fc03919550fce232926087870394231439f89da185a1c8c5cd0a8a1b3435e86c713ee24f4287859709e10e3e7f98cd4870317cc66a43558cc2248a196c0b1066a0c3a190cff918690c3e04a82630132096a126c095013627c411984431eb906de2c281b683fb15042c2833f066247d47a2824d064106de0c886eb1af106ce0f48fd08213029c1774099821207c404c825703662432084c09901ff40ac15140998ac6026407f810904aa07f4474809b099a32dc0db41fd8212158c5a681090ac6095c0fe88e9008a359c12a835501fe026419691fb013203fc084825506aa07f42b188e902da0854187432d842a0bac187c32d1bf237d46fe830f19c107f61aa825501fe02642b181fd06aa095407f8099067e0e0407180eb138e06da1c0c1090ac62d3411c43558212158c0b7c9f10b11042612b80990ac604242c38255036605bc31f809b06a2004412886631bee0be20b7c1b3013209540b742e18a7a08e20b7c22f02dd07f61288283036d06a629284cf178205dc623410984ae04240d9923e82131a8c04c8109082a104404d81b6827f0fcc3404109899a3e6404d844f0c4a0014117892481ff011c12a80ff01860d0c0f68257235a091c0228603084a042207fc1ed0ac6095c65481fd027e095479b81a90b1222f44f891ad1fc6133425288f5131e19a473880ff19e60f820fec5631952095c12a9200827f095c0f68563027e09542668f36827f0e041aa800504ae07b404c8563089e111c09f82e103fa006405f809304aa026c79b8e9b245622f415188d9074d07f61c08ff7008a095c0f6856304aa180c12881fd01fe471a1c0c563002200d43f38250827f07b400a80c1027e42c2170c25504ae07b42b184a51e6d0a1683f90df1519026604c81b3800a2cdc14240998132158c0d986850d22095c91f86d91fe60f6a0d9ca1101330954287856304ae48fc04c8a530d0a1a44023834d036601d420e89ff0742407c74f409985c208e412a8257186a359c28785630b12095c28785630be617bc10e809885c30954287856301363a1c396834d0d0a1eac413428581360cca11bc5b920b5087e2ae85a6843b030c580421785062a12104c9030dbe241a0e4d0370351053e13187dd04bd03269268236810f0e6c410402997ea053c57e801f18ce021c4ed80c917020ddc645837318e2148c0148c7b073630042b4913508a900a60148c8d029e2bf400f8c67039203245c08377191608241b98c710a463cb44d887470fe6479c1f380e1004a276c5618671042e133474a84ac842f00a4646801f18ce085c64340c98392034c0a78afd0412007c6338029191a13fc5098373182e31c4064860c8413082460241c9839231ec00f8c67029e2bf40128029191a021c1bb8373191631c429190e5190e085c101821f0a9a15247678c4c842f154c27f81f523ce) (ReplayFast.packedGroup 6 0xac62d852b006e22740b38c5700d62dc410081cf18a501ae0b38c5717ca00dc57680230a5622740158c5b0a020124627840b0e8e1fcc84280290cea3a640358c5282cf00ac62d81670a5600dc44e8be50056316c0e78c530aa6082c3ac8b70841701247488c4e839f00dc5768049189e01ae565837518a100de0158263008200ac62d8049189e4244289802900d6314428c80371a22315c803840118aa138c62984e70a5614920b3c5ab183901ae0248c4f03ee3f5a024cbf90056316c60e804918b216ac1b88c5117ca270413d874318a61ecc3a6888121963032024c1cf15da218460e8bf9039e2bb40fb8c3f041a2f944e087430e9a082c0b38c51105e0b241658c31009208f4274823700d60a52024c041005630745f289c10e863144024851d187e08343a687b7181a20bc1658c3103ee13ac13190eb062a1b642de84d1077108f60158263183a30fc1068be513821d0c3a6882f059630c4164823d1dca15f211ecc1d187e08344e087430e9a20bc1658c31009214743db8c0d0082073c576802b18b6439c41085a90b3216f413d86d111ba314a0b3c1cf15da2fe460e8c3f041a2f944e087430e9a082c8e18cf3183a073c5768fa5187e059c11bc5431cdd059e2918c1d17ca073c57681f70056316c12e82631d7232cc0b3856d18a609ec2d488ca82cf13c4128866702cd082e5fc8265205608f464b8c50839f2f940e7837718b1073e0158c1d04ba086c0e7804113621d1c3f981f70056316c86591e718a60f9c26b8ac30b5219c487286d518ae0fd401441f7983a00ac0fb8c9515d907de020830f005609740fb8c4f17ca00c462d821b13621d243a387890fe6082c62c837318a2148c8658c531e4a2b0c1f386710daa3cb401492090c52393c62b420b83ee0ddc62741f783ee31642868f7d061d07de0158c5b17ca32545768375081a31443a38acb0fe6314c8368c1c80573074105802b18b216e40028210805701040fb820b166e313c266837118a2021c629802b0b0631b4027857f0b7616b43638095183a3e9410188210d7640ac5f2825b187209448f383e71cc1082e576820b18b207dc1bb8b23189d082e02081f70b721be41058c4f06e6314441086390c960e8445b889a83ef07dc105cb27166e2bb460e8be504362dc406c830f106a252410841f7983a313c0fb820b0b720ea462c837706e22bb46288fa508ae080c216858117c9082e0fb8c4f0b723164105837118a1082e0fb85b918b2313c105837715d9082e0fb8c4f183a3e94101858518ae2f944838643120107de60e81f7041608461da902b1195082e04c80e704b500ae15183b9072a034c04c80e7181a2dc4657802b0ae907de0fb8c53183a082c15183b9072a02646068caf0f421d7c90e87d884172bb4627820b07560ddc1b98c5918a2148c8e88441221d082e60e83b5119616941bb823718b107de62781f715da0844126820b076909362b083ab1fc643ec30e42118546082e1cd81ce83ef313c10582a307720e6c00281f68417158410583ab1159082e60e83b511960e7482d41f798a20dc462c41d9808214220e7c37318a1071e061819d848a09ba0aec2e902b9046e020803b0109039676a81a4814736b427f8dcc810324cc1dc406d8ab60202020c041014601b411790b7046101b603680e50146046c36b834105e64224204406d81ca028c0208341166e08cc11785b900da191c17940e5839e039407380410236104420c9225082e1b143668b370d4a1b5c369879a81cb028c02081d9038e08cc286895680db028c02081a500d9028e1a180a3033a1fe40fb811b00820cfc0e381cf01ca16148c1801122221044586833681cb067405183430ff207dc02086d70d8a16fc1318e8302360104366833f0d8a104420b80e483ef010459383c2833b0d0c05180951181046e05180410686067408d87f9008a3ee491f411b823601048038232833b046c02086d70d8a34ea08dcf55008103965d686a5066d028e2638e93008101b685b822e8083028c036852b06660104051852b251501b6072806d013616a402089a70146146c0fb84f90682279410589b10e8a1bf484f853680db010452381f71312028c27c89a7067e0d0c4f2825f04c6082c4d890df0e8e28fc3f985b121262b0a020c0e502360d0c19f804121be028c4d3821103ee13e41a0806d01320bcc3118649033a26745058ab30b62479c26281731ede2b120cec0a3134e084428d81f709f216ac29b87ef0fda1d2c3f989c1070501b60368041067e0d0c0ce8255187244420cec0a30a560d0c36b86c50b7e232a036c0a30a5608cc87c4041814614ac1a0819d21de067405189a70422146c2958341053a20244f0826704ee1fa43d9874d152e1f643db823d141627f402089f915420e6c7d28011054601b412682f284ef269c0ce80a30422146c0fb84f9068209dc179429d833a0d0417989a70146146c0fb89c10e8a1bf40ce821109f209de31185370b5224aa0cec2770146269c108852b046236bc511898d13da3e94133819c84ef0b7408d419d89b20124535411b814614ac0ce40a382360a740518277145a03944cc8343067e437c5578a810c76281c8858ef30b6109de07285d5068609dc13140e5812e1222051c29d023628841a1833f21be28fc0fb835301ca2624015807d0a6605cc05187150e9207dc31d838686a7)) (q (ReplayFast.packedGroup 6 0x239c0ad81eb0e121f3c3ba90d5060502f602f8906812f02f42668096817b010405e807b000a009c0618095235a241404b81f108823dec14d864508862bc447d9297044d025e03d8005004e030c8d68865017a025c02f89072282240205ec05f120e01ec0028027018646b4432908b1202067426488e680ff0614480405f920a01ec013807f012a00140c88893120621940f082e70226071c79188e7017a11d4077908b12021b9c18b894100be23ea077c15701861ba404b817f0e5e1dd409782730b4603ba097c23b0132094c9108302817b01ec03f8027000a071c44980bd163903be364859f071e3fcc12c8e3c817b01fc03d8095032221944818f2311ce055c81f872f1e061dd43e880bd000a009c8458f8f120102f603f807b0322009c061826f10ca044c11d82531f3e07dc47f849700e901fe482807b004e09f42cd853f21fa45bc124827080f701ac449405d88860a8a013c04100f6009c465805d120a083405088c31206241c09780910dda21940f080ef11fa10f447d811500fe02f40dc81bd0266235430f841d0caa198433188ff11ce3c8c23f81830e661cbc408901905ba17944c540bd80ba009c48288cb1186240c097807b120e03bc47e807f0122219421e88fb022a078419e813111fe12cc0ac906f210d01fe05e807e82630104106805d0142009c48288cb120601ec483812f01de23f4048886503c21bb4461833d0926198421e841d075623ec30f842f11f204547378125096e02f40a9908681df14c4371906f01dd04be020805d004e232c837828f1202241448186e300f6241c19685310ede19cc1b1886511aa23f42ef811315d2015c1f78cf280f7009c481807b120219c402e890520de34c4298836280f7009c46583ab00ba241436e8671041a230c48188f90b1e14c405e824f11fa01ec43280b120de34c431688150efe0e641ab843d11f617f431881190052015c89e863f11b501ee01388cb1186017448283ab11f2093c47e843d0ce201742fe807a81df26cc03fc3ab11f101ee338805d1a6241bc48286dd02e646e40f08113120200a4880885500e9009e04a80ef02e22404372805d1076079c46180b900fe0f9c106820300c241d480b90630fa61f3c3c988110ec21e8c0ba8865036e241c0ae906f20fa3ef4013812f026206fc69886b90c0e18b403d826b13461d4c3c787890e0a496403e83791fc20d7a03dc07b21510576372815c82eb0254077817112021b9441d90750fa61c9403084b103ce230c05c833d036623f409a8175029106ce0b9809501de05c4480805d1076018483188d5041a028430f8079030a130a0b8c8c300fe03bc1d488f9049e21520a5c1e715c504462c2908100f103be02e890480ff04440778907012a01740308905118623ec69886dd20de17f408c8631108a41f4014852b0e42240489e90f1206e1e8c1d4807f257e23e2077c11103ce083402e80a10b0a1bac03c85bf03fa06444328f2300c2241446188fb11ce02e48ae811502ae24041d488f9096e093c07788fd0c3e2352088c095107501e602085850dd64b1c2df405d80ba230c0888901075223e404a883b088601e2088c05d012a20ec0888865041a130403091450416241a088c05d0222240410681b7120e1b840a5805f012a20ec2a281351f7a0b74064414b91f606cc3e98725029623547f584468223017404a883b11860ea422188f900f323ec2c981da80bb086c480807911f6240c373805d1db21f4c392814b11aa083417688f911860a3c8198cf311f901e602e88f90436240c48086e7051e230c21f903311f9017e21f88fc80bb240c10d89010dce232c14788c30b1e034c10680c502e23b643e88f03045214ac29e854306ca31bc432856f022608dc483888d030a45148a081830222017402f8079100908de37485f31cfe036c192882311fd08a63738ed90fa61c94062828f0452015c11b8907065a219421f811322a623f211bc04100ae1b9c8a2886501623fe418790f3064a0cbc0969073169e0ae40878a27107e11d432b8772845346b44328e1b22c223520b8c8fb11960314481821b12021b9c1068ed90fa61f443928f03029623541768615046e08a41b280051eaa219478e88e702e202a46b391fa82e32adc0b88fa7007e006a0b8c013051605c211bc2ed00ea28540f691ad047e180a114c20d0436240447d88cb12061b9c76c87d30e4a052c46a82ed0f9e1dd408c828f0472010430a82ed018a015c07380eb029208fc096860312ee0b5c4038d4b06420a1c47f8f231de2239a10dc8cb0756232c461844111f202f419e88fd026a47bc1ac87bb0f4e1e943d6881d0f7a1f146ba84270d661ad41dd821b120e110c1dd81f111f619fc1de886511fe02c424a816511a228540d5421b826a23e425b832d0886219447d81e106f61cc447f84cd02a63db4468420d99da2302105c08122f1073e238887682cf437c3b5406b84060114114404995fe48d201bc03718b201246278f7b006e31640248c4f16e201ac85b8aec80d72f940158c5b00d642bc60e406b97ca01ac10d8c1c80d70124627803718b214340358b0918ad01ae0248c4f006e31643a387f30e921f2c0158c5b17ca07dc1008c531eaa0f9c03585a9077213040b380290cea20342458aff1819059e02490c1189d01ae3a387f30056316c0248c4f1c5a4304014403797ca) (q (ReplayFast.packedGroup 6 0x1bbc41d88e712b60a249288901088623ec4bc85e70001023602e805f011a04c404a80c8811b009c41e8063120e188c02e805f004e025c481808d02de20ec05d88d5022302f40ba40bb81ae018c4838027205623e4138858d017608ec12290d511ce0ce402c88fd14860a1c4148e85226e32743bd40978c46017402f8097004d035e08880d7120904460318907004e0174364877d11ce19642cd813105ba08242c5818311aa04cc25a88fd087e23ec246815c81af009c02f805d0b3604c4311808d1d1d018e02e805f004e024419a8aa7035e240447384b106720444098890301360b741b786e7107607ac03186cf0b161b0436485a30b4a167c4c389cd0e46164447c85df08ea23fc48280bb0d623c6c541815b11fa1f3c3ed83570e621f0c096914908b1018e013805f02220174048890102620b740d7809b12060cd403188d5028e035c48286e922761c8c47d84771ef1051e00880192059035e02e80911202009c1b7883b03d6017404889010dce009c55388e7096240ac811827511f2126c05b858d11fe056c32d8ecc80c7009c02f811100ba0244480836f1076240c3738aa711ce0ce4815818311f2018c8118271120a02ec24d823b1dba23fc3e7815b0cb61dd406b830511fa0a1c52141118b36044204bc82b025607140e6859b1f6240ac04a809704ae09540e4823281ab0cd489140638022018a067c4fb1c2902f6197824504b9023602080c3235a01a47fc81b505e643cc3dc8e7880ff017402f8bd70261017602e817f011a009c06a886500ba023404a80bd11a9017602e80cf011a009c0e3890710ca239c19b814710da052c221807e8297044c03a81f6825f08bc0028230819f023401381c71e450176432867100b9031e482883b0c4e2352046c21100f3017c013859b011a06740678475025e40ac03c812b107a20ac7d481cd03a6031c0ab81730b06052c87f81ce82e7010423a861924f620a446888770de626ea0abc0410a7615042de8a0d0c3226ec93d414b8a82160c37d40cf833a023402f8027019e04bc03c882b0476219447389071a620caa097c0cf02e60ea40ce886511ce20ec47c88d50672055c25b80bb0295033e482808d8082009c02f818513ee15fc2c1917b24ae1514377859b025e194c3ab8cd316020a9429481cd038a033c0468392825f0104013805f24ae166c377841d22f6060c19b895b025e3d9440c82a30722110c835412f8082009c02f917b24ae166c377841d13ee060c11d81b712f20e4469c843d025d06de02081830dde009c2cd895b00be45ec19b85450d520cea0d9c0411f8d039602080e508d20694753863680bb009c48381b300ba3e842cd821080bb017447341b380ba0354013419d804e0616122882a81ab071c473405d920e017406a817f8306235206ac8d500be009c03c80bd80be009c08981e120de080c1328905120602f441d827f190a37443b1823b048e1b3c3a28185064e055c17e87790ef61da439b82c5058605fc2f18ace817b009c81588f9096e044c0f0832702ae0bec06a812d026a23f430f8a43105210ec1ab89610f4e1e943928f030179061614385e900d2132a03cc83d0b36044403c85410c31017602e814785120c9c0ab805f04060784089813305be06143b681470eee035435b8300830b2a24482405d85120c9c0ab805f040601745eb821101a60784089813305be051c16686b52079051e144832702ae1dc43b687370ece1ddc0bf896d05862f3417e405d80820a241648327004e044c099818500ba051c34485f10bd61a720a3c041004e078416e8157033a042402b8147190a1c8411d9192833b0bec41d806101aa25644da868b0521017602f80750be6017402085850b0d017601380750be61ba406d843f12c601720c2c05f006e01d42f983b28307017c01382ed0c2a1f347e18211018640541f882470c0608ba0b9c0ff004d04c602080270422030c02f81ed026246b439f80691ff243cc2d2902d084a04ec2b489630932111a098c04102e6110c013805f042204c40f680c3235a02c40338ff915de0eac22086cb104215a2098c05f03da009c0619015047e182c09841738082009c10880c300be05cc8d68abb00d23fe48798183202a091c73c418381222354482890702eb090c47341738422010401380c300be01bc8d680571ff243cc096906f0e4d05c6463825a82bb110448041598476222c7b28f8b11f1054e80a82471f5d04c6117805e825f239c43289010e72241a04bc6fb0545018e00c82c680bf011404b806300be188c449854d045502f65b2908e80c702f41518041012a018c44980bd1202009c2cd805f0c4607a4175812f0b0a04c44fd841c8263009c04a89010cc241241ab89f31075018e4498063017a04c402f406380c6017a098c9010dd604be48385350bc20d8a05ec0bd112616e403540bd817a03be0228dae817b009c2cd86f317b216fa04bce1900bd018e31182ea80bf224c04b883b00f6241404b827d0a7214fc37780270b3614ac031805f0e163ec433280bd11f23cf405d865101de23f421f898281df3e0c3c881350f7502f6020853f0a721bbc2cd870b0cca18547b290490ca2090202fc027012e09f42cd807b120a14e413882450a7e09248b7866511fe467459586551866175c11d8063017a017c0778901008a05b43288b3d167e13342298b4081df) (ReplayFast.packedGroup 6 0x942051c29506f617447fa80a303ba039c1678dae814743040138295065a3a84069837b0ba23fd435086950d3e19c44d08297147a0494140805b06e60c9c2fb85f30702028c43d82e9023a0b440c8896903f10e0602d8bb517562e8427f8f250aaa3b0a051c1790146355454f8dcc86e726846158c0716d6307c27f8a9e852f17447fa86a11f0e0a5c2018aaa852f0cc43508295065a3a842e88ff51f0e1a7c19c85f306f619c41c182d10ba217dc0c882970032127c34f825e852b0dec35086950d3e1a242e8804706e20dcc198899b10520a5c8ed801907020b4414a823d004e0ce42fb849f04bd0ce6140833887031a7c19886a123b620a44cd837306e2011c344867104be016c013828107060e0419c4383804e41bc60d8d87174e364c6c5811308e50dee19890aa86f3134c0f943738ba20cc414b801325290dc619885d1008e242a1b7c01113cd0aa66c08ccb055230aa0c8c6950d120442016c02d24fe32fa016c031005a307a023c04703220cb42504365a0de0d1a1a2c16d23f60baa18ccc27198e0b046e74281a06a28cc8a540df81be08ca12bce1119d60aac6ec41b7836e19240aa85b9207606da041c083054506de04a85830afe096437785b30b722d240db82a30886095c3458345086e0c6212bc6ef0b0615fc2dc8b49036e0a8c220825904ae2c9c8d142578546134c894892d11d506de04a85830afe1bbc2dc8b490b660964593825722520e8c0138117036e06540784257812a160c2dc8257019a231c013828084af16cc2c1857f0dde16e48be83a704e6095a0dbc28f20ae00e40db80f1015609c20cdc0271b51063e0c7819a86c710b422542d98a164592124c053002e00e40c481950491052e16c8a1f02950b66850836282970b64342814a86c7287c285917f06c613c2152c5b50549059624a816503de06aa1b1c55f02950d7e22e846e8197117c065435d8abe017c3a74359a06e01347b980cd23ed0526030808d1f6e05221a9c16d03fe0baa1a1c6c918023e521a0c0270b6d0cfe479914707bd05fe004836702fe058c78f433d8d5e059a004c00906d10cee04d826286730c9c66d4335814e08ba195c10300350ca6179864902110c9e0898874863b025400280a70a99093e375824e81f332446628b87198632e407c8b02862b14047c981f482d305a418a8c2507d600a218dcd1d02f22fb218bcccf062e00a41548000862f0aac923431582d20fb41fc8dc88083010424e430b8082116a084c04102110c1e0208504860b0104270430380821572180c041149d048e020812285ff010435342fd808244fa094c04102510bee02083c885cf01041f742d980820f6a16bc0410d750b36020830a833701040cd42cb808226fa163c0410b590b1602091c4858701042d042a580820ec2056c0410159029e02080a6853b010418d42958082211a148c0410c810a3e020835c8513010442e428780820c1a13fc041137509f602083a484f701044674277808223ba139c0410e51022e020808a8433010410c408580820212138c041083d0636020818c84df01046d3426b80820c72132c04107e5095e0208564849f010495e424d80823a52124c0411ce5091602088888487010445942418082498211fc041139508f60208d4e8207010408141938082064a11dc04115e108de020847a83f301040fc422b8082118a114c0411fbd086e02090f2842301044bc420d808224ba105c0410d3507f602090f483ef010493841e18082499a0eec0412411076e02089e8839f01043ef41c98082271a0e3c041080d00260208008838b01044af41bf808224f20dec041127506e6020887e836f01043fe41b5808229f20d7c0410f6106760208798830b01043c0418380821d720bfc0410e7505d6020897682e701044a7416f80821b620aec0410da10416020810482b701042e941598082153a0abc0410979052e02084ba828f0104224413180821092088c0410839039602081dc81af010457c40cb8082103a063c65102a9030e1f080bd80823cd43ae40bba3ce2f7a04bc041137e0942046c1e71f7d01fe531889e80c7010487880d10ff9017e020857a80bb1b1c254405990e214c41e7402780be009c02e80630a560644483807f107a025c0e9808d120a016436e81310a820b64063408d80c6017c2a2808c80b3009c41e805d00c60644483890500b2235405d816f022102ee02c88d500ba018c0c88907120a009c2dc811080b3241416e8027205623e441e805f00ba018c03f883b00b214ec2a08fcb09e245447da88fc80b301740318191120e24140138097019640ac47c883d00fe20ec481816f0b1a02f4473833900b223f452188291e7a44da04bc041004e40ac47c84b700ba018c03f883b0322241c2958abb11ce0ce40958275026208242c582dd011a241404b88d51a6201641b188fd1202290c0f78b191395025e48282dd0f7e241a046c05d02621944031407f81860d92031c02701ae018c6e8883a80c70234482807f03062354013805d012e02f4473806302660b7448380bb231623f42209251120102ee02f808d120a060c46a802700ba025c05e88e70512018c483865921aa27dc48182650ee21db43bf87770652056417f4097811a241403f8063004e025c0b78f8d0abe039204bc041011a24140c188d5026601fc16e80d700c6241c0138095030a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc32486ad006611040c34033888e134c1d4882502fd00c63638613052100be02583a6805b060419b40258222199411e400d840600340ec802d006200942a28027005e479c1f382810af20302017c031005e00942a0854500ed00be0428025021e00bc018802d03b2003401985450b72080c2d480c11e6615e41408048810b0094087802d006200bc0ec80330b72080c2d483e7080601268f38137004e331c6658bdf1972331479280f9069617243c18ca30f5e0122017c545004a0c0c338802d005e021410185a91dae26c2017c545004a1504018802f004e01de65d8bdf053e0ac465c80a3197900be01280df0066009c5818c91008600b4018802f17be00940878cb901e6021427f81d9198e0fdc1a487830dee01dc3d78545080633144ea85c9078a0f1c661842308a20e341d4844c810b066c0188025005a15042a285b9040602140b580a4833700c401281d90a8a16e404a80c10bfa3ccc2678371055105ae1f391e6814b33bc5f9829f0562337467e80a3814624c2042c031004a16e40878027055100c60b580258b5216e4019802d006202140138b03199633340128e2d1d7e0292042c03103b2009c66340318062080c01689b10e8e1fcc3a48789001a00cc2a285a9010a479c7168859004e0f9c4c283631b9102160ec8085004e373a042c5a9040600b44d887470fe600c48f385e70aed00c62dc81d90062009c6e64031840600b44d887490f1200c4052819b0b7200b40ec85410a8a14ec1018dd500523ccc8f383e707d2113c72b86f30109066e101802d03b200342dc8e3723cd00b60ec800d0066150429d82030b52078c01681f5004e36b465f8b2f1756239488f82010aa215540cd84f11aa2172c2e685cf06be016a0fac00d0b7207d2016c0270059043e0ec92490146133a016c1e3001a32fc472802d03f20ad46c3402d801a078c087802d0b7236c465f81d9040616a433884cf0532094c2aa8d5083f3043c924848483c7078c0068027197d078e0ec800d006616e40fc83a9045a36bc26a81e303eb009c6d84085820202120f1c94d040616a40fd8ab103ea1d0c3a387b30fe6078c74b8e2a83c716a4120802703c509066d683cb179507ee04a890f004e07ea116c00d045907e60fc8027001a00cc2a285b90406307c6d88b2f0a02008c6d7844d089e07d426a842307ce10143a18db31b561ebc84d82bd1af62d146cb41f983b2003401985b9040616a40138dad183e36c45d58f9b1b5e1d1c26a87f303c738b46d941d9801a076420a81f903c608b60138c1e83f736cc15e8d9683c7078c00681d9082607e401388e083f3078c0ec841307ce00342dc8203129a26aa0f1c4cd0b7200340ec841307fe10541f38545004e00b465f8ccb17be33346628f250f061ebc79d89dc83b3133433741bd8b821c34861408584ca09040de8a0d085e119a00fcc2b1baa0b04665400d9d0600cc2a085b90a76080c04a879f1ef6492c56390c11b0a0764006806103c6007c01388531b9219d46e3401f812a097c0428b63003e0df40fd8d19058231e200fc01f02f207e40138dd4810b025474b805b0752199404241f9804e29ec66641e3840616e40198e830f3e3dec92590c103b2003403085b50b7a2b1c6c28e5f0a8214ec0fc81e317b507e60fc822d1731093e5bc8b9305822f4a0f1c5b91b0a3dec0f1822d812a07ee33a885283f30b040fc400d863e00340138b3283f316a45bf867505320aac2a881fb16d9078e0138bb683b3492c56390c10f3e3dec019864d0b7202546c28e830a8a0364013885110a617846e740d9a3be433c1608b9501b2331a0acc15d1c65021623c8a5f106222bc4274041809608da019c22d0a8a080c2dc8107216e00cc12f8041089a098c04a8c390b6a16f42a0853b054640ac6528801022210cc1ac81e2808313340138364806716d42de90b7020e151404a803303b2231c02683dd03f2113422584d308420214020815883f3025446383dd045a15146798e6f03f107ee0ae84f083c742dc2dc82030b52009c0fd81e3049e2eac6d88cbf0eb2041c2a9855516421f946d486051aa1093e01383fb049e041c666424f856a07e20f1c1fb004e42dc2dc82030b5214ac60f8c2b17be2dac3ac810703c6154c59087e5180e181461141fba16e009c01681f9040607ec05dc0bb183d07ee01390b703f60ad465f41fb804e42dc2dc82030b52479c6658107076e0d2c4f18cc319460ab47d48181197107e61168027183632ec16081071b2905ae2da841b0a8a03020aac09501e104765ab88c6820f0474101810707ce218484a8027072e19148374123804e0e5a08ec86102a9041e32281fb01bf473c28581230de6191415240c1849e17f2052c5031c15006600c84e50a1617c42fb82f305f2209c16882cf00ce01a4060816b03e20292060c069018a41ec5c7828b07b2112a00cc0190386070405180de8033028c04a85d1043a0064348868501320474135830705a209ec06080df83ba0c3a060c099039a041c11f80df079a30d200cc5d101460064786823f059e198c072831301be03020c3c1870545037e70980448183028c06085631399030600c8f0d0ba208fc3318095051e45d437682f90bfe08cc16c8b168033174410e80a3012a03040fc8fa704ba192417982f900321d3c06f41f981460c3a08ec969018a0a3a00cc0190516) (ReplayFast.packedGroup 6 0x9c50d40f7a14216241b68433037d033e00f851106a2003c7cc80978b7642841b6843d087e1bd2021c04304ce033a015ce93218204e407b811b21823a4c00f813901ee06c401582c1012e2f2207bc1b101ee2e3443240f781ee2da40be8864827306c40a98b9519f22fbc0bb886482370aec15e802881ef05ec432409f804e01f48608dc9013e009c749807d0582309204fc02700fa331200fce93003d027609c8f54803f000c8608027003d025e0bc886480fb10b420082348007000c84880451fae055421a821b1a9603ac2b784e709ca013c1b5912904be40ac04b4003a182000c7dc834d069e14bc765913d1eaa397c272800f072a0db4216809d01ee01f404f8bc717a22b6c5d786771596088c2d582990aa62f3a04fd13d1f72397c297807d1d960e5404e809f1596009c6dd40f7a182000c7dc852f1eaa3b2c1ca834d09ca0d3c007836d085a02742198f2d09e6046c5c98acb07460e8468980f71a3a19d4745411ba182000c7dc852f1eaa3b2c1ca834d09ca0d3c007836d085a027489e8e5f1596093c04f8a4c81ef1334105826e813f2e7c04f82c118fd02766908e5517a62d742068acb0e8612bc724407d972634845f68cf7159615246894003a182027400180271999000e208809d000610645f7807d057e33e203ec411013a331c0c683a3162204e4691807d1efa1394796818f02ea070408d825301a632c41078c9a80072b2c03e8f7d09ca3cb40cd8401013a061c279813907ce0d5c0c6818f07460e540ba80f703822c3c68b8cc30236094c0698003041e32620cdc40100fa02740c38f7d09e610641f38357031a0e5407b8beb057e33d20c3c0271989027603e8f7d09ca3cb409c841108024304565818d074602740c781750382046c12980d3030e066c0d48e5116b6370c6b9820f1a8906a62ca806b0cea009c18a80231665066e0138dc8830f027403e81391efa430420c818d04a601ac1ca8acb09e6061c0cd80291f9e1d0c3d9874d0f1a2e247268dc11ae222046a1419b830e027403e81391efa13941f38419031a0e8c0ba8253072a2b2c27484f306ae0b0407b8c7715e610343a182ab0f661d347fa8bf71812220460c4187a1821064208813900fa3df42728f2d013a06341d1817504a6063c0e0811b01a613a40c382c119062bdc6138c11041e2ffa0bacf2d031e05d20c3c3091fea05d60ee837901c902768608419013a00a401382bb1b49054e04e80290576387a04ec2bd058200da03ec09d0832397c09c841107ce4304565818d072a01f40a98175005203d40bc81bd004e37020bac02707ce0d5c27e80f71d61054e2b78357172e054c5c880f71735054e0138bb70ade2e5c1ab80f7058205d207bc6750b86154c2298b890f3a1e343f187030f921fc433c83c70782122c24785710c1203dc0f2842a80fb397c03e8b7b17aa0b045ca407d8ade054c48d8d2317de2c446928d1501ea170c2a9807d2036326a0a9c15316c2392c72c8b9f1d7610320a9c1530dfe3e6a0a9c7430f1a2e7c0b5409d8822106420090c1013a31f472982c11a3902768608401083202745658d131c920b04639409da1820f9c2008419082204e40a9824f00fa154c2b789171cbe061c690831b0cea06341ca83850f421e743c687170f921fc404e849101a613041dc85a90ae106363e382a2830f009c1008223166505d65658b7682d705ac1608acb18e905ae5658d1482ab424427290c682a7347c63f82c11ca904e628685230f3e043c007843f213904de15b8706825304e425c410f8a9600342a340fb807602d45938eb881f30b0467e40f383622192078c14b0bde22f206fc5230017002c0068972818f009c60d40c183522192059c4cd1709028e09a81e700c2089203bc04b009a0632019c0270066028c04a80b30a9a194403b40b3814602ca03bc633053a16da019c077054600146b38c3502ea077c01380770b1614ac04a80331201029604a9065000a025476980a71d060d0203bc09500ee0eac28f8095014602941b38fef0167001419a40a58146001401380a5014e02ca052c0a5015e038405880a3012a153422180c08167009c26680a5015e038405880a307561b3c00280b302a603042218e6f129503060f88129198102ce0138095015e461c05881f10d923cd48cb8443088204a411d9119067102960f883ab0a3e001404a890d043e169c2b3825e81470254832408591f608ec0b04077a35e14341364053873a0a8a019c7d7120500c6759835a802f00c400b8eb700a1005e0db8031001a025400b8913211216648c380470066014c020804d00960a8c16b844309a60d0c03b90070d86018a03bc44306860f7a031c02721aa0e22029c03100a300341194041922601340204031812a03ec06381b7012a00c403580f10dde16fc2cc86491a6e20842218ebd15b100c60db86ef018e16fc2cc803106860a8a018c0450c9206dc0638033016602ac37785bf0b3247fc01880951a6e110c2698fb900c60cfc884846b166100ce3778095088234da018c0950dde00cc26e803100a206540c481db0d9236bc0db86ef0ca216fa028c155006500c630880310492244a019c033036e1bbc04a8443010216fc84480c680931bbc35582ef15ca06745214033a25200cc3288dae80671bbc0198f43036e16fa019c095036e014c028804f122608dc1268daf009e)) (q (ReplayFast.packedGroup 6 0x6920a9c0950137012404d414b889a000c73a41398cbe19744c88e9a826f0e9c185843a82630cc479f4127804e4a4a08ecb2d1b424a4c1ba80031b31043e277828d04a1010e131825d00aa010c331902b21d503fe04a889681f70254089886e80d701ac22240f9a052416207bc2e5062100a60dd8f0e80030c5c00082b7005101f603e83ae819b191400581510a42147c0c840ab85460bf42564039843610c485f4017802e00e4806809b036e112a00bc0390156033400b844c819b02c41dc40ab832a06840d18ff1031202c4055815b0072110c90b80cd00a20ed201cc0f7007210f48008441248903de05580f7087e09c496082f281ef02c426e80392002113c328823321c50336225811f04e203340934079812a01e202ec6bd00b901f603e82a6815b070c05640418be6010207ac4e9073d03ce27683d681af060c13b40ad83a602b203bc21901ad00d653f8861206e0054026804f009601dc26e80351fca1114166833b08d2096c2bf812b12fa4234128844d027e193c2d98c2e80530a8415c8be0800300a4000829f062d03c605382f681a311140078216813b43047498340812f0bc47b04049a1821444584882d0006007c0118b3700920bec61a922510ca009c4498221126a05e42e340498a22007c0138351069a100459b90c11786008c1198064807b009c023869f0f6a219200ec0270f6a03ca007c03501da0124413803d004e00e404b80ed009203c46c4801d0026003c04e8203001a2c6471982f3029a0b2452183e7213a278c1d6834923ce247204ecbd901d9025e02480ed006a00f404d805105f1012607880ed004e00d401e801101ea1d4432880491ede01d40ea8443097e3e74598809d10ee4644155809716524a741bb8d7e809303b407a803d013619440138035001e012422083a906d22cc2024c011001e047c01a8039007a03b407a80f1013619442bf846922fa02540138013088e03fc07b818b032e0144177814101ca03442cc804881ef026c07f857f08d245f4377911100a2025407b898f1cc24abc7ad40f780ca2cbc59c8b3507ea23ea07ac0ed0072098c12f8027006a00f4008800f0c9e194431e80f5100224dc08840f581da19440138035007a003c49b803904c603b407a82f5032e062c328864f0c7a00d4009815901ee34e421a80e5208643ba07bc027006a00f459840f581da00e4078803d0022011c07a8f6f1d9e1944932863d1a72225207ac2630662097c40091b3036503c626a80ed806a36ba06dc52705c5027665f8b0306ee332200cc0a70c8e02741798151003241da038c6110a7201c206cc6ef075234da040c08104ad033e0238864816b04c4241860301d9029659181b0813f007c59b8262813b142c087402f809e00ba04bc3d323c901de20a8076811301d44b780c6810740ac461408185ba04dc8f0407d85660ac4014406d82962c642f588bc80d7062c0cb80e480ab13ac273810e80471434774802321820d02021c16f021d010637480da8047008c286835100223dec328810f0a3e00ec82d90c1063a0ee4020825f100213440c240419ef6008c131403b8ca2003417c40238046287c2dc803b06ba23a201dc50d06a2008c50f834d0b7203c40088f7b191e148482d8229061e444441c83b8804714341a685b909da2c6430788bd02ae02942218080803f007c0738023003e00ec868402380463dec00f8b37002e02548408f7d09ce401c2008d490c6a00ec52a868b023a01045f4844d04ba32a482f4023803e039c00f8f7d09ce401c2008d49166e18d47bd800314aa012c026804104ba008c0f788250d863bdc19e83b4803f007c7bd8dbe805739f4175401f9d2200ac01d9295003e3dec0018e931efa3ee407084e90802010c0e580552375010e83f80e101d200ec0ee846d011239e41808f60805700ec94a801f014e00ac01082f880572c9c01d9295003e029c04a8f7b00063a4c7be8e9109ce3bdc82e89510056009c18c402b80d6137a011c25d1d3a0ee487f80810546297c8ab401f9ef608cc00f402188863ee200fcfb9242e3ee42008b271d2200ec7bd8003003e008405a83b91a6e1b040414021964e0ee4023832505ba43fc69b8a5f0db61bbc0358c4b1152226483a889f128a18aa00fcb271d223a4c7bd800301f647741dc90811a6e1bbc4934003813e007c7be84f3164e0274749800321822b2c894802b04a601f42e180231a4e2fcc58a8d19196a327c07a802100d9008e8608003013a007c5938e93225200ac129807d163e2bec1608023191230ac60a8043180501f658f8b671a5639746ea8d771a9a008c021402b80fa00ac15e82bf17e501f669580290576388a015c0f9006d007e001807d003e10442978f99004e371a00fc01f0a223e641a8800f005604e404b801f0a220d4400790c11d262cdc01580cf027203dc04e818d075216a412a807d0c9a027c009800301b20db4148844d0dfe145c311847d06121e1448a85c302d613dc34b853681b304e407b83a901ee025419283610b32334c0ae839f01b207a442040cf803e14441a8800f0056033c09cc6990d1a0a442198f430451033e00f851106a2003c0158b37013a01f400180cf01ee04e41b4806b04660ea4565815320fe37844484153848a0cbc43b4139803e14441a8800f019e03dc74990c102720d840c6413986d6334c2cc815d0237) (ReplayFast.packedGroup 6 0x13421f8141041239bc3fa404d8546167400b804501d60014226922b034e0cbc0454043843600e41518031002e011403380e301d600140018f2d086a13ac8158d1b009a1054021808b0fce467a026c4210372010e0d383328073005c022806700d2038c0758005012a0414301808f059600e4218820d089a069c9158e9b23e642b402640318132005c02280e301d60254028805521be00c40828603011e0b2c01c843112a23e1c0e3804d0dda47ca018c05100aa038c0758047008a072400b806900860d3c02e8b750e7a437c01891cb03a1017688488fa8087014402a90df01c603ac023804501ce02640e48017000a025402e8515084213344108063087e1ba4021848113b20cec0d3868f050e0554251404380a2015486f804500ce01a4075821b07fa3b840214063802e038c0758047008a02640e4805d0842208426680050a2a014402a90df089a018c10d83fd0596059c8df843305b6082c179807c80c711340cf814104fa128a02ec05101c603ac022806906a213a411f80e301d6011c0e480170235015607180eb008e011404c81c9002e019c0348005012a091c00d8103020a015402e8d4912a2416a02ec51508422c0424b882101fa0f5432e81b512c5015607580e3008a01a403382470036041408180470132072400b8005069e23ec28a9109044e2c0425380f5088d0146022806700d2038c0758d4b0262092c195404d968610e44e7404b942e073a01cc3ff007100ee07186c904e9005e84a80e7000a0254199892b0096013400b85fd008a019c03480e701d600ec20d923c8077038c07581c9000a0ccc02582f3002e409c01d804500ce01a4073830f0ad60bd4016801b0cd60414086404f8ad6352c73c821a809b005c790804b808a001481d4043812a2d7c8f9403b8076025400b8ed48077025400b850f0b123a9c2af81c4802f005c2f5804301c603ac2f98eb50075010e07580e301ce01140348067008e072400b85f30be217ac7e4804716020c3c12f83310d121a8486f90ad004e0ce40828db6802f011407180eb008e07240348203002e0f9c2fb8351004e00f64cf80ba8077011c0e480e70079005e0228005002e0024118401783ae011c0228067089e112c85a83ab002e0dac1ec906f029a0222017c337013d00660078146801700bc0058645012a153400280df214600648d3812880170334017809500da1914005851f1ba2015427682c30a42264c0a8803b07563f9c21e845505aa4b3201dc64501be002c28f805509da0b0c0178095019a264c0a8840310ae142c8f9844d12e225f473781cb015a049477b80c0805f0334322803b09a2002c01783b500da142c021815080770ee4017c03b005d0126019805e806b089c21088fa805f041c6d74029801a011401d8dae802f0cc47f3401583d63b640148b4e8013026c04a81450092002401a80508013002404d8015054607bc41085b30b7615fc234801704b206dc8ee81ad05e6058c4d4927a802f002404d8015054607bc41085b30b7615fc2348a270cfa0a3c93d82f3214601e200ac0270012026c00a8259036e005c04d85990012011c2dd81e1022d0056004802f002a20b40524015813616ec017801507521664004857f08d2011c04a804b009a40dc12d81b111ee04fc13f84131435013604d85bb0b320054234857f028a003459882c707460e6c017811d0012012c1d4804721aa01744788361023e069c49c90a3057e12fa025c02f013600242bf84690b76051400683a90b320054023804b036239a40078fe5142a3fdc223813f12fa464468d846d15ca018a025c153094900be0a2809b001216ec19783a90b320254017868b033a17b404d85bb0b3200241978095005e1a2c0ce8145002a012c17980270c92286a025c095206e0142017c02f0135005604d8015005f01440a24025954a05fa00ac0150012011c04d8145001a012c026804f0256277c01282ed08d215fc232861924f6156408785db1f6a096c035819320e100964ef804b0136013404a803505e6428c03c8145009e026c00a82f300e2495c3778469005e16cc012402f813616cc0174079813604ac004816503de110c22082af035e064c1ad402f805e0a8a004c09b08d2051400680091dd2025c007809503e6051c15183a324da01e45984097813611a42bf8009001e01d4221855705060bcc30c84ca8013026c2bf8469028a00340ac85bb0b66025c221843d001234e4179822b01ad025e04d85b30b7605642c28469012a051400682a302ae495c176864903e6025c59b868b01e640ac2ac8143009e0e8c072819903a205c204bc09b054616cc2dd81590b0a11a404a8145001a055c92b843f0c9206cc0f9809701e6049c3368243095621dc1d180791269049e04d8585028a003419b8126812f026c0a281570c920bb42d985bb001a460c0018013012d035e30c88328013026c2d985bb0afe11a48ca815709a6056421e84cd01360ea42dd85850b66078404a86c702b6000c004842108ce035a0adc6c702b2055c266809b0b6616ec0a2800d0ab2014459b81fc82af026c0a2815701360a8c2dd85850b6607840ac857f08d20514006813f089a03cc4268cd281e704442ec80f303f9049e431812682b323ec04d858504223e6450e807914b5055e59b8050828b051403d4155809e0a420a9c2ff088d051601d8153028a))) (q (q (ReplayFast.packedGroup 6 0xc00b80d3001e000401080170959003e1f383ff004e22341498d971b462ea44058d9a80030064010803f0006005c06980350002009c0088013001e01d409083e707a621dc6de8dad1b9a202c5d8401390ca0084013801700263e4401b4011807e00140084001806a00fc00c8005000200468d68c43017e15ca000c0010022005400c8021007e000c187825f05ea006c28a8801009225fa00ac019004200fc0018017012a1454187825f0a8600cc19b8af500b5004600080050a1608cc00c803f0002097c02d8021061e0cdc83f802d000a006c28580110bd20bba008c03f00420c3c01682f5000a359c0018017012a08540188353114e426400880c707a203fc1f383968003008400084ed003a180400a8025003e05b41f380050006084c091401f89da00842fd80050032359c01f82d301a2007a012c02109da483200ac0050029007600e805b012600042768035000a008400b8095004a0874053825123123bac17086f4804b0014000801d00b60094173810909da00646b3821d05b61fec66b81b2804b13b400280210006005c04a803906fe05b410e8213114e0d1c4648025010100e600280190619007600c803f04bd000601a803f0032001461a802109e200042e784db00b622c41304001806a00fc00c84f1000a30d4010800300023bd402d8261066e0c8c8af80d10841000600280191ace008401f8075061e00b400082db0211004e01080050026007201bc8771ddd00d600c8021007e005c002899524bd007619b801c803317e400c80050651006601080b100320cdc07080e9015202bc14484ca803300d407080b101d2006401b403581622234010c039002e113c01a80390042135417c80470406009c00183e7007900e60108649006b010c01c8021006a0bac025841b018d012e037899e808701bc01085f3011200e4002804d02d900e6010800b00710086010906f0085008602182dd009600848ba8139000a013602683448097265c021c03f002e00140278043008e012c192833101120b9c0288cd50cc221e402a405186620c9423a80548097011c021803f002e1ab44c38304808700fc06a804f007e005c002890900a20cc402586ad05ce105406380fb004e010a028c0171212013c01f8095004e2194791890300a2016423a8abf1e4e241202ac09510ca0146481852d11cd013e00b8900809b04f4094404b8662221201bc99f006d010e02c89048063000c00280ed006100fe002803b801236ba01cc005047100d600b844e806302bc01f402580fe121c13c402383da005c4884021806648aa00fcd670026098c01681fe803702a42b5401383da46b405881cd035500467068d8f0b56383a001c09d002e00148608003089e052c0784003813a18f432780052182029c7498003003e002400b82a3018a008c177801b1a222c2420880130022139c22381c1038604dc05585a5029d006e0028017122200140048017054603140f6826304be3d840c0802d1f5225441d340139a222c24208801309d2111c89b80cb07c5005e00b8005045e0e2c00b80051525005e002801705f21bc401083ab012a133422084430c92006c749834f0026030c013816911f5006e17c86490886133401083ab000a006c01280271981009632886490886110437881f1012a01d40c582c5006a0efc47d401b85f2110c22084cd0de2008400d81f10756001404a8031004a00d608080c2804b110c47d80090c921ab432884410de23f1401283be8063006c00e4021803607c4002890c8037008400d809518d600be00d807a8043009c01780310a56008400d83ab000a38ec717801f166100c600d83ab000a009c0188d91013a380a018c027005e006c07081f1012a0a6c01184cd0882002c2218084805f025400d854d07560014013801f1662036c722401b800a04bc00bc0a7002b002c119400780c20052002c0e7000e001412f80090665001e00b804500ce038c075801b075613340178007016a3a4c1658027025a058447d8443087a00c448288c311fa09a447c4031808a019c07580e3005e001c12380b4805f03ac071804500d2006c1d5804b1d2e1344266801700ce001404a81050c060b2c218802f07ca091c05e402f813242b436386c900ee100428a8272800f005c00d804500d2001c1a7805c800f006c266804500d2019c073870f002e110c210800700620264022806901ce0bcc027802e80370114033806901c603ac01a809300b6335c2b6893f003605cc09d844d007211840d9804500ce03ac07180690216024c05a8017000100e6071804500d2019c00d80eb020a0a1401d846e806b0a8c0188017008a019c03480e701c603ac01c804303960c846a591bb011e0cf425580b5000600d2021c039054600c400b804500ce01a407380e301d6001404a821b00861abc8f986c9106e014402a844d2456069c18781b9160a013443b802711d901560288095008647cc10d8031002e011403480e701c603ac00281411cf6015421f922b069e0dbc19d88f1066d015602280670546025402191f30d5e014403480390d9220dc1ca80310132005c0738005089e028402a88771b6a37346de8dcf1b962ec46e1851909ea154c5cf85c31fb5015600b804500ce01a410180e701d648f420c82f306c9014604a804323e61b2415186af043604b401c803101ce015c8a180b32402) (ReplayFast.packedGroup 4 0x6ec8204001804e011c00586e9000611042218025099a000443580a3026a219c434807512de00cc05b80b910be169403b81688003000c2208001004e044c00382dd05be0024019812d026a47ec46b40098172020c00f40078006011c22184cd08820084005808900120d5466a866311ce23ec47e85f511fd000e00389008003033c014800f0006009c003800b001a000400a82dd11a63bb2003c0270982240403080cf008e2424017800b000e00a400d82dd002600aa00dc029001e006a015c2dd0055006e77680b91185001e00d832522ba044c00386e711f610fc0208919124204d47c288228037009c00580470036110c03a81168037002c0178eab006a0042005c00b003619246df40358006057a002c003000900ce0f381488063018406e402f80060042000c00101b100b60008206804b00041bc402380020192010c0011e0d007e00083b4803b000441d401b800201cc005903a8033000c84440179dba1f5438e80f8802b000c75e4013800621ca008c0010771003e00191fe801b000c9164005801a3dc2001c03b008a003404a800901910006000802f0c72000401786cf0d7e008400281f705ce08bc4bf802e8003001400c8023000200840018017000a025400780530956021c23081110dea009c02f8b30801f000400c8021007e)) (q (ReplayFast.packedGroup 3 0x4220800712062414002801d004e000c16e8cf2800f000400488fb120a00740f38027075223e40308ea90e361c9442240058002110400e8001000a01840f38091120e235448286dd1a6203da002c00911f6219400e8005118602e446a80270266045401940058002001c002890311aa0074005901d1209002e2208000800b1bcc0024009887a0002003c00101de110417b40018022001c151859900320002003c01d1202241472087d50e3a009c04680b70172230c09580108003007448081eb004e008c000890505d6005a000c01d1202009c0008907071600c2001c5310dc6000c40188170c5d000e38f872b011a) (q (ReplayFast.packedGroup 1 0x28c47c4005800a241400188fd004e240c01685af0409001600e8027000623f405188f9010600740008027000623f409a80b90066110c08c88fa8007) (ReplayFast.packedGroup 0 0x188fd0002007401380050752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30936 : (runProg 6 (evenMask 217) (s30936,get4 s30936 0) p30936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s30936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u17 17),(R Z6212 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u108 Z2164 108),(R Z7065 u83 83),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3016 u90 90),Z7646,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),Z5209,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6522,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2358,Z7162,Z2358,Z2358⟩,Z3201⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z6749 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R Z7248 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3323⟩,⟨⟨Z693,Z6030,Z693,Z693⟩,⟨(R (R Z1892 u33 33) u38 38),Z6900,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u86 Z2788 86),(R Z7499 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R Z6294 u88 88),Z985,Z985⟩,⟨Z2187,(R Z7086 u88 88),Z2187,Z2187⟩,⟨Z3068,Z7731,Z3068,Z3068⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5278 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1292 26),Z6586,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2390,(R (R Z7187 u82 82) u83 83),Z2390,Z2390⟩,Z3222⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5744 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1497,(R Z6777 u83 83),Z1497,Z1497⟩,⟨(R u113 Z2622 113),(R Z7282 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3432⟩,⟨⟨Z714,Z6100,Z714,Z714⟩,⟨(R u104 Z2009 104),(R Z6932 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),(R Z7519 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z4854 u32 32) u96 96),Z88,Z88⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6386 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 Z2274 108),Z7108,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3109 108),Z7775,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z331 79),Z5451,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1308 26),Z6690,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2454,(R (R Z7206 u82 82) u88 88),Z2454,Z2454⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5810 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6825,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2686,(R Z7369 u83 83),Z2686,Z2686⟩,Z3467⟩,⟨⟨(R u79 Z742 79),Z6130,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2104 u33 33),Z6978,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2912,(R Z7545 u88 88),Z2912,Z2912⟩,Z3722⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5116 u32 32) u96 96),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6446,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2329,Z7131,Z2329,Z2329⟩,(R u127 Z3153 127)⟩,⟨⟨(R u104 Z383 104),(R (R Z5619 u38 38) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1398 26),(R Z6731 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2518 49),(R Z7227 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z646 79),Z5972,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,Z6880,Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z7449,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6174 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z2133 u97 97),(R Z7040 u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u26 Z2978 26),Z7584,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,(R Z6224 u82 82),Z973,Z973⟩,⟨Z2168,Z7069,Z2168,Z2168⟩,⟨(R u63 Z3024 63),Z7659,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5236 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1236 26),Z6536,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2367,Z7170,Z2367,Z2367⟩,Z3210⟩,⟨⟨(R u65 Z450 65),(R (R Z5728 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R Z6753 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2568 113),(R Z7255 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3327⟩,⟨⟨Z702,(R Z6046 u88 88),Z702,Z702⟩,⟨(R Z1897 u33 33),(R Z6904 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2800 u102 102),(R Z7503 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z6318,Z989,Z989⟩,⟨(R Z2212 u44 44),(R Z7092 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3093,Z7740,Z3093,Z3093⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5283 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1296 26),Z6600,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2397,(R Z7192 u82 82),Z2397,Z2397⟩,Z3226⟩,⟨⟨(R Z510 u90 90),(R (R Z5749 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),(R Z6793 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2645 u83 83),(R Z7291 u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3437⟩,⟨⟨Z718,(R Z6108 u83 83),Z718,Z718⟩,⟨(R u104 Z2064 104),(R Z6948 u88 88),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,(R Z7523 u88 88),Z2859,Z2859⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4858 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R Z6398 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7115,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3113 108),Z7807,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5460 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,Z6700,Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R (R Z7212 u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R Z5816 u38 38) u102 102),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6830,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2696 u100 100),(R Z7392 u83 83),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3495⟩,⟨⟨(R u79 Z746 79),Z6138,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2109 u33 33),Z6991,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2932 49),(R Z7556 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3746⟩⟩,⟨⟨⟨Z179,(R (R Z5141 u32 32) u96 96),Z179,Z179⟩,⟨Z1135,Z6456,Z1135,Z1135⟩,⟨Z2341,Z7137,Z2341,Z2341⟩,(R u127 Z3164 127)⟩,⟨⟨(R u104 Z394 104),(R (R Z5655 u32 32) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6735,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R u113 Z2527 113),(R Z7232 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z657 79),Z5988,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6884 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2743 113),Z7462,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3566⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z6184 u82 82),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2141,(R Z7044 u82 82),Z2141,Z2141⟩,⟨Z2986,Z7611,Z2986,Z2986⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z6232 u82 82),Z977,Z977⟩,⟨(R u108 Z2173 108),Z7078,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3049 127),Z7684,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5249 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6556,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2374 u38 38),(R (R (R Z7174 u82 82) u83 83) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3214⟩,⟨⟨(R u26 Z465 26),(R (R Z5735 u32 32) u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1483,(R Z6760 u82 82),Z1483,Z1483⟩,⟨(R u113 Z2573 113),(R Z7264 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3375⟩,⟨⟨Z706,Z6062,Z706,Z706⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6909 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u63 Z2821 63),(R Z7509 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4759 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z6346,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u108 Z2219 108),Z7096,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3097 u44 44),Z7756,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u86 Z287 86),Z5300,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1300 26),Z6620,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5791 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u86 Z1535 86),(R Z6797 u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u36 Z2664 36),(R (R Z7311 u83 83) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3452⟩,⟨⟨Z722,(R Z6116 u88 88),Z722,Z722⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6955 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2886,(R Z7529 u88 88),Z2886,Z2886⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4874 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),Z6408,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2295,Z7119,Z2295,Z2295⟩,⟨(R u108 Z3117 108),Z7837,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z349,(R (R Z5474 u38 38) u102 102),Z349,Z349⟩,⟨Z1371,Z6710,Z1371,Z1371⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z7216 u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5882,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6842,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2700,(R Z7401 u88 88),Z2700,Z2700⟩,Z3501⟩,⟨⟨(R u79 Z750 79),Z6156,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2115,Z7024,Z2115,Z2115⟩,⟨(R u113 Z2947 113),(R Z7564 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5146 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1177 u83 83) u88 88),Z6478,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2345,Z7144,Z2345,Z2345⟩,Z3177⟩,⟨⟨(R u1 Z411 1),(R (R Z5660 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6739,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7237 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z669,Z6008,Z669,Z669⟩,⟨(R u36 Z1821 36),Z6890,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2774 u38 38),Z7467,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3578⟩,⟨⟨(R u79 Z793 79),(R Z6190 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2145,(R Z7050 u82 82),Z2145,Z2145⟩,⟨Z3002,Z7631,Z3002,Z3002⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R Z6264 u83 83),Z981,Z981⟩,⟨(R u108 Z2177 108),(R Z7082 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3057 127),Z7702,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z249,(R (R Z5264 u32 32) u96 96),Z249,Z249⟩,⟨(R Z1287 u81 81),Z6566,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2381,(R (R Z7180 u82 82) u83 83),Z2381,Z2381⟩,Z3218⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5740 u32 32) u96 96),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1493,(R (R Z6765 u83 83) u88 88),Z1493,Z1493⟩,⟨(R u49 Z2597 49),(R Z7270 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3392⟩,⟨⟨Z710,Z6090,Z710,Z710⟩,⟨(R Z2002 u40 40),(R Z6915 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),(R Z7513 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4827 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6358 u88 88),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2230,Z7104,Z2230,Z2230⟩,⟨(R u108 Z3105 108),Z7765,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5434 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1304 26),Z6660,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7202 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5800 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R Z7340 u83 83),Z2678,Z2678⟩,Z3458⟩,⟨⟨(R u15 Z731 15),Z6122,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6970,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 Z2897 104),(R Z7538 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3708⟩⟩,⟨⟨⟨(R u12 Z146 12),Z5066,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u86 Z1122 86),Z6434,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2318,Z7125,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z7850,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z365,(R (R Z5604 u32 32) u96 96),Z365,Z365⟩,⟨(R Z1392 u83 83),Z6721,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2510 49),(R Z7223 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z622 15),Z5959,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1770 36),Z6862,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2718 49),Z7426,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3519⟩,⟨⟨(R u79 Z754 79),Z6164,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2125,Z7035,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z7574,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5161 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1189,Z6490,Z1189,Z1189⟩,⟨Z2351,Z7150,Z2351,Z2351⟩,Z3196⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6745,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z7244 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3318⟩,⟨⟨Z689,Z6025,Z689,Z689⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6895,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7489 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3593⟩,⟨⟨Z927,(R Z6198 u82 82),Z927,Z927⟩,⟨Z2155,(R Z7057 u83 83),Z2155,Z2155⟩,⟨Z3012,Z7639,Z3012,Z3012⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R Z6218 u82 82),Z970,Z970⟩,⟨(R u108 Z2165 108),(R Z7066 u83 83),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3017 u90 90),Z7649,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),Z5210,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1205 u22 22),Z6524,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2360,Z7167,Z2360,Z2360⟩,Z3203⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z6750 u82 82) u88 88),Z1471,Z1471⟩,⟨(R u49 Z2549 49),(R Z7251 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3324⟩,⟨⟨Z694,Z6032,Z694,Z694⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6901 u82 82) u83 83),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u86 Z2792 86),(R Z7500 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z6302,Z986,Z986⟩,⟨Z2189,(R Z7087 u88 88),Z2189,Z2189⟩,⟨Z3071,Z7732,Z3071,Z3071⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5280 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1293 26),Z6588,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2393,(R (R Z7188 u82 82) u88 88),Z2393,Z2393⟩,Z3223⟩,⟨⟨(R Z507 u76 76),(R (R Z5745 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R Z6778 u83 83),Z1499,Z1499⟩,⟨(R u113 Z2623 113),(R Z7287 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3433⟩,⟨⟨Z715,(R Z6102 u82 82),Z715,Z715⟩,⟨(R u104 Z2010 104),Z6934,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),(R Z7520 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4855 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z6388 u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 Z2280 108),Z7109,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3110,Z7793,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1309 26),Z6692,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7207 u82 82) u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z5812 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6826,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2688,(R Z7376 u83 83),Z2688,Z2688⟩,Z3488⟩,⟨⟨(R u79 Z743 79),Z6132,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2105 u33 33),Z6979,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2920 49),(R Z7553 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5127 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6448,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2331,Z7133,Z2331,Z2331⟩,(R u127 Z3154 127)⟩,⟨⟨(R u104 Z386 104),(R (R Z5622 u38 38) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u12 Z1402 12),(R Z6732 u83 83),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7228 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z647 79),(R Z5974 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z6881,Z1809,Z1809⟩,⟨(R u113 Z2733 113),Z7450,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3546⟩,⟨⟨(R u15 Z760 15),(R Z6176 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2134 u97 97),(R Z7041 u82 82),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u26 Z2980 26),Z7587,(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,(R Z6226 u82 82),Z974,Z974⟩,⟨Z2169,Z7070,Z2169,Z2169⟩,⟨(R u63 Z3025 63),Z7677,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5238 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z6538,Z1273,Z1273⟩,⟨(R Z2369 u38 38),Z7171,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3211⟩,⟨⟨(R u65 Z452 65),(R (R Z5729 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R Z6754 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2569 113),(R Z7256 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3328⟩,⟨⟨Z703,Z6050,Z703,Z703⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6905 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2806,(R Z7504 u88 88),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z6336,Z990,Z990⟩,⟨(R Z2214 u44 44),(R Z7093 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3094 u44 44),Z7744,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z5284 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1297 26),Z6608,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2398 u102 102),(R Z7193 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3227⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5750 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R Z6794 u88 88),Z1510,Z1510⟩,⟨Z2647,(R Z7292 u82 82),Z2647,Z2647⟩,Z3439⟩,⟨⟨Z719,Z6110,Z719,Z719⟩,⟨(R u104 Z2065 104),(R Z6949 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2872,(R Z7525 u88 88),Z2872,Z2872⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4869 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z6402,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7116,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3114 108),Z7814,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5461 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z6704,Z1343,Z1343⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7213 u82 82) u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5824,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1758,Z6835,Z1758,Z1758⟩,⟨(R Z2697 u100 100),(R Z7396 u83 83),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3496⟩,⟨⟨(R u79 Z747 79),Z6140,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2110,Z6997,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z7561 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3747⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5142 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1155,Z6458,Z1155,Z1155⟩,⟨Z2342,Z7141,Z2342,Z2342⟩,(R u127 Z3165 127)⟩,⟨⟨(R u104 Z397 104),(R (R Z5656 u32 32) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u12 Z1414 12),Z6736,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2530 113),(R Z7234 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z658 79),Z5990,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6887 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2744 113),Z7464,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨(R u15 Z767 15),(R Z6185 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,(R Z7045 u82 82),Z2142,Z2142⟩,⟨Z2992,Z7622,Z2992,Z2992⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z6242 u83 83),Z978,Z978⟩,⟨(R u108 Z2174 108),Z7079,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3050 127),Z7688,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6558,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2377,(R (R Z7176 u82 82) u83 83),Z2377,Z2377⟩,Z3215⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5736 u32 32) u96 96),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1490,(R Z6761 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z7266 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3376⟩,⟨⟨Z707,Z6066,Z707,Z707⟩,⟨(R Z1923 u97 97),(R Z6911 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z2826 63),(R Z7510 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4773 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z6348,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u108 Z2223 108),Z7097,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3099,Z7758,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z290 86),Z5303,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1301 26),Z6622,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7199 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5797 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1536,(R Z6800 u88 88),Z1536,Z1536⟩,⟨(R u36 Z2666 36),(R (R Z7317 u83 83) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3454⟩,⟨⟨Z723,Z6118,Z723,Z723⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6956 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u104 Z2888 104),(R Z7530 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4875 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1110 86),Z6410,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2300,Z7120,Z2300,Z2300⟩,⟨Z3119,Z7839,Z3119,Z3119⟩⟩,⟨⟨Z353,Z5484,Z353,Z353⟩,⟨(R Z1388 u83 83),Z6713,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7217 u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z618,Z5954,Z618,Z618⟩,⟨(R (R Z1762 u97 97) u100 100),Z6844,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),(R Z7403 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3505⟩,⟨⟨(R u79 Z751 79),Z6158,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2116,Z7026,Z2116,Z2116⟩,⟨(R u113 Z2952 113),(R Z7565 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5147 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z6482,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,Z7146,Z2347,Z2347⟩,Z3189⟩,⟨⟨(R u1 Z414 1),(R (R Z5661 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6740,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2541,(R Z7239 u82 82),Z2541,Z2541⟩,(R u127 Z3298 127)⟩,⟨⟨Z671,Z6016,Z671,Z671⟩,⟨(R u36 Z1822 36),Z6891,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2775 u22 22),Z7475,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3579⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z6192 u82 82),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2146,(R Z7051 u82 82),Z2146,Z2146⟩,⟨Z3003,Z7632,Z3003,Z3003⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3868,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z982,(R Z6280 u83 83),Z982,Z982⟩,⟨(R u108 Z2178 108),(R Z7083 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3061 127),Z7704,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5265 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1289 26),Z6568,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2384,(R (R Z7184 u82 82) u83 83),Z2384,Z2384⟩,Z3219⟩,⟨⟨(R u26 Z478 26),(R (R Z5741 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1494,(R Z6767 u83 83),Z1494,Z1494⟩,⟨(R u49 Z2598 49),(R Z7271 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3394⟩,⟨⟨Z711,Z6092,Z711,Z711⟩,⟨(R u104 Z2004 104),(R Z6916 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),(R Z7514 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z6362 u88 88),Z1023,Z1023⟩,⟨Z2241,Z7105,Z2241,Z2241⟩,⟨Z3106,Z7766,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z309 15),Z5440,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1305 26),Z6664,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7203 u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5801 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6817,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,(R Z7356 u83 83),Z2680,Z2680⟩,Z3460⟩,⟨⟨(R u15 Z735 15),Z6124,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,Z6971,Z2083,Z2083⟩,⟨(R u104 Z2899 104),(R Z7540 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3716⟩⟩,⟨⟨⟨(R u36 Z148 36),Z5068,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6436,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2326,Z7126,Z2326,Z2326⟩,⟨(R u63 Z3140 63),Z7851,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5605 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1393 u83 83),Z6725,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2511 49),(R Z7224 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3264⟩,⟨⟨(R u15 Z634 15),Z5960,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1774 36),Z6870,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2719 49),Z7433,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3521⟩,⟨⟨(R u79 Z755 79),Z6166,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2128,Z7036,Z2128,Z2128⟩,⟨(R u113 Z2958 113),Z7575,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5163 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,Z6492,Z1192,Z1192⟩,⟨Z2352,Z7151,Z2352,Z2352⟩,Z3197⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z6746,Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R Z7245 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3319⟩,⟨⟨Z690,Z6026,Z690,Z690⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6897,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7491 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3595⟩,⟨⟨(R Z938 u17 17),(R Z6200 u82 82),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2156,(R Z7058 u83 83),Z2156,Z2156⟩,⟨(R Z3013 u90 90),Z7640,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3845,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R Z6220 u82 82),Z971,Z971⟩,⟨(R u108 Z2166 108),(R Z7067 u83 83),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3018,Z7650,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5211 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6532,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2361,Z7168,Z2361,Z2361⟩,Z3208⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1473,(R Z6751 u82 82),Z1473,Z1473⟩,⟨(R u49 Z2550 49),(R Z7253 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3325⟩,⟨⟨Z695,(R Z6034 u82 82),Z695,Z695⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6902 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u86 Z2794 86),(R Z7501 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z987,Z6310,Z987,Z987⟩,⟨(R Z2210 u44 44),(R Z7089 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,Z7735,Z3073,Z3073⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5281 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1294 26),Z6592,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2395 u102 102),(R Z7189 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3224⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5747 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1500,Z6785,Z1500,Z1500⟩,⟨(R u113 Z2632 113),(R Z7289 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3434⟩,⟨⟨Z716,(R Z6104 u82 82),Z716,Z716⟩,⟨(R u104 Z2013 104),Z6938,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),(R Z7521 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4856 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),(R Z6390 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7112,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3111 108),Z7795,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5457 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1311 26),Z6694,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7209 u82 82) u88 88),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z5813 u38 38) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1712,Z6828,Z1712,Z1712⟩,⟨Z2691,(R Z7384 u83 83),Z2691,Z2691⟩,Z3489⟩,⟨⟨(R u79 Z744 79),Z6134,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2107 u33 33),Z6981,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2921 49),(R Z7554 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1129,Z6452,Z1129,Z1129⟩,⟨Z2338,Z7134,Z2338,Z2338⟩,(R u127 Z3162 127)⟩,⟨⟨Z390,Z5627,Z390,Z390⟩,⟨(R u12 Z1404 12),Z6733,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 Z2525 113),(R Z7229 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z648 79),Z5982,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1810,Z6882,Z1810,Z1810⟩,⟨(R u113 Z2738 113),Z7453,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3547⟩,⟨⟨(R u15 Z762 15),(R (R Z6178 u82 82) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2135 u97 97),(R Z7042 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u26 Z2981 26),Z7596,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3854,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z975,(R Z6228 u82 82),Z975,Z975⟩,⟨Z2170,Z7071,Z2170,Z2170⟩,⟨(R u63 Z3037 63),Z7682,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z233 65),Z5241,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z6540,Z1274,Z1274⟩,⟨(R Z2370 u38 38),Z7172,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3212⟩,⟨⟨Z455,(R (R Z5730 u32 32) u96 96),Z455,Z455⟩,⟨Z1481,(R Z6755 u82 82),Z1481,Z1481⟩,⟨(R u113 Z2570 113),(R Z7257 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3372⟩,⟨⟨Z704,Z6054,Z704,Z704⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6906 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),(R Z7506 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,Z6338,Z1016,Z1016⟩,⟨(R u108 Z2217 108),(R Z7094 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3095 u44 44),Z7747,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,Z5294,Z284,Z284⟩,⟨(R u26 Z1298 26),Z6616,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2400 u102 102),(R Z7194 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3228⟩,⟨⟨Z512,(R (R Z5751 u32 32) u96 96),Z512,Z512⟩,⟨(R u26 Z1519 26),(R Z6795 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u36 Z2653 36),(R Z7299 u83 83),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3445⟩,⟨⟨Z720,Z6112,Z720,Z720⟩,⟨(R u104 Z2066 104),(R Z6950 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2880 u40 40),(R Z7527 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4871 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),Z6404,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7117,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3115,Z7816,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5462 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z6706,Z1364,Z1364⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z7214 u82 82) u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5843,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6836,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2698 u100 100),(R Z7397 u83 83),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),Z6148,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2112,Z7008,Z2112,Z2112⟩,⟨(R u113 Z2943 113),(R Z7562 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5144 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,Z6460,Z1171,Z1171⟩,⟨Z2343,Z7142,Z2343,Z2343⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5658 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1429,Z6737,Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R Z7235 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z659 79),Z5992,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6888,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2745 113),Z7465,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3574⟩,⟨⟨(R u79 Z786 79),(R Z6186 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2143,(R Z7047 u82 82),Z2143,Z2143⟩,⟨Z2994,Z7627,Z2994,Z2994⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z6246 u83 83),Z979,Z979⟩,⟨(R u108 Z2175 108),Z7080,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3051 127),Z7693,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z244,(R (R Z5260 u32 32) u96 96),Z244,Z244⟩,⟨(R (R Z1285 u81 81) u90 90),Z6560,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2378,(R (R Z7177 u82 82) u83 83),Z2378,Z2378⟩,Z3216⟩,⟨⟨(R u12 Z472 12),(R (R Z5737 u32 32) u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1491,(R Z6762 u82 82),Z1491,Z1491⟩,⟨(R Z2593 u82 82),(R Z7268 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨Z708,Z6078,Z708,Z708⟩,⟨Z1977,(R Z6913 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z7511 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4775 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1020 u82 82) u83 83),(R Z6350 u88 88),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨(R u108 Z2224 108),Z7098,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),Z7763,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z295 u102 102),Z5309,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1302 26),Z6626,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7200 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5798 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u86 Z1546 86),(R Z6802 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u36 Z2667 36),(R Z7331 u83 83),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3455⟩,⟨⟨(R u15 Z727 15),Z6119,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6957 u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 Z2891 104),(R Z7535 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3704⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z5062 u32 32) u96 96),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u86 Z1111 86),Z6412,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2303,Z7122,Z2303,Z2303⟩,⟨Z3124,Z7841,Z3124,Z3124⟩⟩,⟨⟨Z356,(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),Z356,Z356⟩,⟨(R Z1389 u83 83),(R Z6714 u82 82),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u104 Z2500 104),(R Z7218 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z619 15),Z5957,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6847,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),(R Z7407 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3506⟩,⟨⟨(R u79 Z752 79),Z6160,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2119,Z7033,Z2119,Z2119⟩,⟨(R u113 Z2953 113),(R Z7566 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5158 u38 38) u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1180 u83 83) u88 88),Z6484,(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2348,Z7148,Z2348,Z2348⟩,Z3194⟩,⟨⟨(R u1 Z415 1),(R (R Z5662 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6742,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7240 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R Z3316 u96 96)⟩,⟨⟨Z676,Z6020,Z676,Z676⟩,⟨(R u36 Z1828 36),Z6892,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7487,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3589⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z6194 u82 82),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2153,(R Z7052 u82 82),Z2153,Z2153⟩,⟨Z3005,Z7633,Z3005,Z3005⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z983,(R Z6290 u83 83),Z983,Z983⟩,⟨Z2181,(R Z7084 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z7727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5266 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1290 26),Z6572,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2386,(R (R Z7185 u82 82) u83 83),Z2386,Z2386⟩,Z3220⟩,⟨⟨Z492,(R (R Z5742 u32 32) u96 96),Z492,Z492⟩,⟨Z1495,(R Z6775 u83 83),Z1495,Z1495⟩,⟨(R u49 Z2610 49),(R Z7279 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3395⟩,⟨⟨Z712,Z6094,Z712,Z712⟩,⟨(R u104 Z2006 104),(R Z6920 u83 83),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),(R Z7516 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4852 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6366 u88 88),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u108 Z2269 108),Z7106,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3107 108),Z7767,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5443 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1306 26),Z6670,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7204 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5802 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6821,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,(R Z7358 u83 83),Z2682,Z2682⟩,Z3463⟩,⟨⟨(R u15 Z737 15),Z6126,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2084,Z6972,Z2084,Z2084⟩,⟨(R u104 Z2902 104),(R Z7542 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3719⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z5069,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6438,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2327,Z7127,Z2327,Z2327⟩,⟨(R u127 Z3151 127),Z7852,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5606 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1394,Z6727,Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z7225 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z643,(R Z5962 u82 82),Z643,Z643⟩,⟨Z1785,Z6873,Z1785,Z1785⟩,⟨(R u113 Z2727 113),Z7436,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩,⟨⟨(R u79 Z757 79),Z6168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2130 u97 97),(R Z7038 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2961,Z7576,Z2961,Z2961⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5164 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,Z6494,Z1201,Z1201⟩,⟨Z2354,Z7159,Z2354,Z2354⟩,Z3199⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1468,Z6747,Z1468,Z1468⟩,⟨(R u49 Z2546 49),(R Z7246 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3320⟩,⟨⟨Z691,Z6027,Z691,Z691⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,⟨Z2781,(R Z7497 u88 88),Z2781,Z2781⟩,Z3596⟩,⟨⟨(R Z939 u17 17),(R Z6202 u82 82),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2160 u44 44),(R Z7062 u83 83),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3014 u90 90),Z7642,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R Z6222 u82 82),Z972,Z972⟩,⟨Z2167,(R Z7068 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3023 63),Z7651,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5213 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z6534,Z1235,Z1235⟩,⟨Z2364,Z7169,Z2364,Z2364⟩,Z3209⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z6752 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R Z7254 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3326⟩,⟨⟨Z697,(R Z6036 u82 82),Z697,Z697⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6903 u82 82) u88 88),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u86 Z2797 86),(R Z7502 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z6312,Z988,Z988⟩,⟨(R Z2211 u44 44),(R Z7091 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,Z7737,Z3082,Z3082⟩⟩,⟨⟨Z275,(R (R Z5282 u38 38) u102 102),Z275,Z275⟩,⟨(R u26 Z1295 26),Z6598,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2396 u102 102),(R Z7190 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3225⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5748 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),Z6792,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2634 113),(R Z7290 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3436⟩,⟨⟨Z717,(R Z6106 u83 83),Z717,Z717⟩,⟨Z2029,(R Z6947 u88 88),Z2029,Z2029⟩,⟨Z2855,(R Z7522 u88 88),Z2855,Z2855⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4857 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1052 86),(R Z6394 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7114,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3112,Z7796,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5458 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1314 26),Z6696,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2477 u44 44),(R (R Z7211 u82 82) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u12 Z586 12),(R (R Z5814 u38 38) u102 102),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u36 Z1726 36),Z6829,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2694 u100 100),(R Z7387 u83 83),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3491⟩,⟨⟨(R u79 Z745 79),Z6136,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2108 u33 33),Z6986,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2926 49),(R Z7555 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3745⟩⟩,⟨⟨⟨Z173,(R (R Z5140 u32 32) u96 96),Z173,Z173⟩,⟨Z1130,Z6454,Z1130,Z1130⟩,⟨Z2340,Z7136,Z2340,Z2340⟩,(R u127 Z3163 127)⟩,⟨⟨(R u104 Z392 104),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 (R u12 Z1408 12) 26),(R Z6734 u88 88),(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u113 Z2526 113),(R Z7230 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z656 79),Z5986,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6883,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2739 113),Z7460,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3564⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6182 u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2136,(R Z7043 u82 82),Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z7604,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R Z6230 u82 82),Z976,Z976⟩,⟨Z2172,Z7074,Z2172,Z2172⟩,⟨(R u127 Z3045 127),Z7683,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5247 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z6548,Z1280,Z1280⟩,⟨(R Z2373 u38 38),(R (R Z7173 u82 82) u83 83),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3213⟩,⟨⟨Z459,(R (R Z5731 u32 32) u96 96),Z459,Z459⟩,⟨Z1482,(R Z6756 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2572 113),(R Z7262 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3373⟩,⟨⟨Z705,Z6060,Z705,Z705⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6907 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7508 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4757 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z6340,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R u108 Z2218 108),Z7095,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3096 u44 44),Z7755,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u86 Z285 86),Z5297,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u26 Z1299 26),Z6618,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2401,(R Z7196 u82 82),Z2401,Z2401⟩,Z3229⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5752 u32 32) u96 96),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u86 Z1534 86),(R Z6796 u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u36 Z2655 36),(R (R Z7308 u83 83) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3451⟩,⟨⟨Z721,(R Z6114 u88 88),Z721,Z721⟩,⟨(R u104 Z2076 104),(R Z6953 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2884 u40 40),(R Z7528 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4872 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),Z6406,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7118,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3116 108),Z7817,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5463 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6708,Z1370,Z1370⟩,⟨(R u104 Z2494 104),(R Z7215 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5851,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6838,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R Z2699 u100 100),(R Z7399 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),Z6154,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2113,Z7010,Z2113,Z2113⟩,⟨(R u113 Z2946 113),(R Z7563 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3758⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5145 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1176 u83 83) u88 88),Z6462,(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2344,Z7143,Z2344,Z2344⟩,Z3175⟩,⟨⟨Z406,(R (R Z5659 u32 32) u96 96),Z406,Z406⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6738,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z7236 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z660 79),Z6000,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u97 97),Z6889,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2753,Z7466,Z2753,Z2753⟩,Z3575⟩,⟨⟨(R u79 Z788 79),(R Z6188 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2144,(R Z7049 u82 82),Z2144,Z2144⟩,⟨Z2997,Z7629,Z2997,Z2997⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z6256 u83 83),Z980,Z980⟩,⟨(R u108 Z2176 108),Z7081,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3056 127),Z7694,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z247,(R (R Z5261 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1286 u81 81) u90 90),Z6562,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2380,(R (R Z7179 u82 82) u83 83),Z2380,Z2380⟩,Z3217⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5739 u32 32) u96 96),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1492,(R Z6763 u82 82),Z1492,Z1492⟩,⟨Z2594,(R Z7269 u82 82),Z2594,Z2594⟩,Z3380⟩,⟨⟨Z709,Z6088,Z709,Z709⟩,⟨(R Z2001 u40 40),(R Z6914 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R Z7512 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4802 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z6354 u88 88),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u108 Z2225 108),Z7101,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3101,Z7764,Z3101,Z3101⟩⟩,⟨⟨Z300,(R (R Z5432 u32 32) u96 96),Z300,Z300⟩,⟨(R u26 Z1303 26),Z6628,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7201 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5799 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6803 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2669,(R Z7339 u83 83),Z2669,Z2669⟩,Z3456⟩,⟨⟨(R u15 Z728 15),Z6120,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6958 u88 88),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2896,(R Z7536 u88 88),Z2896,Z2896⟩,Z3706⟩⟩,⟨⟨⟨Z141,(R (R Z5064 u38 38) u102 102),Z141,Z141⟩,⟨(R u86 Z1112 86),Z6414,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2312,Z7124,Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z7842,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z359,(R (R Z5602 u32 32) u96 96),Z359,Z359⟩,⟨Z1390,(R Z6717 u88 88),Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R Z7219 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z621 15),Z5958,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,⟨(R u49 Z2712 49),Z7422,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3517⟩,⟨⟨(R u79 Z753 79),Z6162,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2121,Z7034,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z7567,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3762⟩⟩,⟨⟨⟨Z194,(R (R Z5160 u38 38) u102 102),Z194,Z194⟩,⟨Z1188,Z6486,Z1188,Z1188⟩,⟨Z2349,Z7149,Z2349,Z2349⟩,Z3195⟩,⟨⟨(R u1 Z421 1),(R (R Z5675 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6744,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2543 49),(R Z7242 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3317⟩,⟨⟨Z688,Z6024,Z688,Z688⟩,⟨(R u36 Z1834 36),Z6893,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7488,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3591⟩,⟨⟨Z922,(R Z6196 u82 82),Z922,Z922⟩,⟨Z2154,(R Z7055 u83 83),Z2154,Z2154⟩,⟨Z3008,Z7634,Z3008,Z3008⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R Z6292 u83 83),Z984,Z984⟩,⟨Z2182,(R Z7085 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z7729,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5267 u32 32) u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1291 26),Z6580,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2387,(R (R Z7186 u82 82) u83 83),Z2387,Z2387⟩,Z3221⟩,⟨⟨Z503,(R (R Z5743 u32 32) u96 96),Z503,Z503⟩,⟨Z1496,(R Z6776 u83 83),Z1496,Z1496⟩,⟨(R u113 Z2621 113),(R Z7280 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3399⟩,⟨⟨Z713,Z6098,Z713,Z713⟩,⟨(R u104 Z2007 104),(R Z6931 u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),(R Z7518 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4853 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6370 u88 88),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u108 Z2271 108),Z7107,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3108,Z7768,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5445 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1307 26),Z6672,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7205 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5807 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z7361 u83 83),Z2684,Z2684⟩,Z3465⟩,⟨⟨(R u15 Z741 15),Z6128,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2102,Z6973,Z2102,Z2102⟩,⟨(R Z2907 u88 88),(R Z7543 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3721⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z5091 u32 32) u96 96),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6440,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2328,Z7128,Z2328,Z2328⟩,(R u127 Z3152 127)⟩,⟨⟨Z380,(R (R Z5607 u32 32) u96 96),Z380,Z380⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6730,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R u49 Z2515 49),(R Z7226 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),(R Z5964 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1791 u33 33),Z6878,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2731 113),Z7445,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩,⟨⟨Z758,(R (R Z6170 u82 82) u83 83),Z758,Z758⟩,⟨(R Z2131 u97 97),(R (R Z7039 u82 82) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2965,Z7577,Z2965,Z2965⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5166,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6518,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2355,Z7160,Z2355,Z2355⟩,Z3200⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,(R (R Z6748 u82 82) u83 83),Z1469,Z1469⟩,⟨(R u49 Z2547 49),(R Z7247 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3321⟩,⟨⟨Z692,Z6028,Z692,Z692⟩,⟨Z1885,Z6899,Z1885,Z1885⟩,⟨(R u86 Z2783 86),(R Z7498 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3613⟩,⟨⟨(R Z940 u17 17),(R Z6210 u82 82),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 Z2163 108),(R Z7064 u83 83),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3015 u90 90),Z7644,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30936 ok30936)
